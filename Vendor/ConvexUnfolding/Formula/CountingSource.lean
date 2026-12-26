module

public import ConvexUnfolding.Formula.SATWeights

/-!
# Unique extensions in the SAT-to-weight counting construction

Copyright (c) 2026 Robert D. Barish. Apache-2.0.

The definitions of CNF evaluation, the digit rows, and their actual scalar
weight compilation are imported byte-for-byte from the existing development.
These theorems strengthen the source stage from existence to unique auxiliary
choices. They make no claim about geometric unfolding multiplicities.
-/

@[expose] public section

namespace ConvexUnfolding.CountingSource

open Complexity.SAT ConvexUnfolding.Radix ConvexUnfolding.SATEncoding
  ConvexUnfolding.SATWeights

/-- The three clauses defining the Boolean gate z iff (a or b). -/
def orGate (a b z : Bool) : Bool := (!a || z) && (!b || z) && (a || b || !z)

/-- Gate clauses force exactly the semantic gate value, so no auxiliary
assignment choices are introduced by this Tseitin gate. -/
theorem orGate_iff (a b z : Bool) : orGate a b z=true ↔ z=(a || b) := by
  cases a <;> cases b <;> cases z <;> decide

/-- The gate has one and only one extension for each fixed input pair. -/
theorem orGate_unique (a b : Bool) :
    orGate a b (a || b)=true ∧ ∀z, orGate a b z=true → z=(a || b) := by
  exact ⟨(orGate_iff a b _).mpr rfl,fun z => (orGate_iff a b z).mp⟩

/-- A two-bit binary slack value uniquely determines its two chosen rows. -/
theorem slack_injective (a b c d : Bool)
    (h : a.toNat+2*b.toNat=c.toNat+2*d.toNat) : a=c ∧ b=d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- For fixed literal selections, identical clause digits have identical
slack selections. Equal lengths rule out ignored trailing entries. -/
theorem clause_slacks_unique (yes no : Selection) (f : CNF) (s t : List Slack)
    (hs : s.length=f.length) (ht : t.length=f.length)
    (he : clauseDigits yes no f s=clauseDigits yes no f t) : s=t := by
  induction f generalizing s t with
  | nil =>
      have hs0 := List.eq_nil_of_length_eq_zero hs
      have ht0 := List.eq_nil_of_length_eq_zero ht
      simp [hs0,ht0]
  | cons c f ih =>
      cases s with
      | nil => simp at hs
      | cons a s =>
        cases t with
        | nil => simp at ht
        | cons b t =>
          have hs' : s.length=f.length := by simpa using hs
          have ht' : t.length=f.length := by simpa using ht
          have hparts := List.cons.inj he
          have hdigits : a.1.toNat+2*a.2.toNat=b.1.toNat+2*b.2.toNat := by
            have hhead : countSelected yes no c+a.1.toNat+2*a.2.toNat=
                countSelected yes no c+b.1.toNat+2*b.2.toNat := hparts.1
            omega
          have hp := slack_injective a.1 a.2 b.1 b.2 hdigits
          have hab : a=b := Prod.ext hp.1 hp.2
          have htail := ih s t hs' ht' hparts.2
          rw [hab,htail]

/-- Every satisfying assignment of a three-CNF has exactly one complete
clause-slack list attaining all digit targets. This includes short clauses. -/
theorem satisfying_assignment_unique_slacks (f : CNF) (hf : IsThreeCNF f)
    (a : Assignment) (ha : evalCNF a f=true) :
    ∃s : List Slack, s.length=f.length ∧
      clauseDigits a (fun i => !(a i)) f s=List.replicate f.length 4 ∧
      ∀t : List Slack, t.length=f.length →
        clauseDigits a (fun i => !(a i)) f t=List.replicate f.length 4 → t=s := by
  have hp : ∀c∈f, 0<countSelected a (fun i => !(a i)) c := by
    intro c hc
    exact (count_assignment_pos_iff a c).mpr (List.all_eq_true.mp ha c hc)
  obtain ⟨s,hs,hd⟩ := clauseDigits_exist a (fun i => !(a i)) hf hp
  refine ⟨s,hs,hd,?_⟩
  intro t ht he
  exact clause_slacks_unique a (fun i => !(a i)) f t s ht hs (he.trans hd.symm)

/-- The actual scalar equation has the same unique slack extension as its
carry-free columns. This is a statement about the compiled integer weights. -/
theorem satisfying_assignment_unique_scalar_extension (variables : List Nat)
    (hnd : variables.Nodup) (f : CNF) (hf : IsThreeCNF f) (hc : Covers variables f)
    (a : Assignment) (ha : evalCNF a f=true) :
    ∃s : List Slack, s.length=f.length ∧
      selectedWeight a (fun i => !(a i)) s variables f=target variables f ∧
      ∀t : List Slack, t.length=f.length →
        selectedWeight a (fun i => !(a i)) t variables f=target variables f → t=s := by
  obtain ⟨s,hs,hd,hu⟩ := satisfying_assignment_unique_slacks f hf a ha
  refine ⟨s,hs,?_,?_⟩
  · rw [selectedWeight_eq_value a (fun i => !(a i)) hnd hc hs]
    simp only [selectedDigits,hd,variableDigits_assignment,target,targetDigits]
  · intro t ht he
    have hcols : selectedDigits a (fun i => !(a i)) t variables f=targetDigits variables f := by
      apply value_injective_of_bounded
        (by simp [selectedDigits,targetDigits,variableDigits,clauseDigits_length a (fun i => !(a i)) ht])
        (selectedDigits_bounded a (fun i => !(a i)) variables hf t)
        (targetDigits_bounded variables f)
      exact (selectedWeight_eq_value a (fun i => !(a i)) hnd hc ht).symm.trans he
    have hh := append_eq_parts (by simpa using clauseDigits_length a (fun i => !(a i)) ht) hcols
    exact hu t ht hh.1

/-- Every scalar solution forces one of the two truth rows at each variable.
Hence independent truth/falsehood row selection introduces no multiplicity. -/
theorem scalar_solution_forces_complement (variables : List Nat) (hnd : variables.Nodup)
    (f : CNF) (hf : IsThreeCNF f) (hc : Covers variables f)
    (yes no : Selection) (slacks : List Slack) (hlen : slacks.length=f.length)
    (he : selectedWeight yes no slacks variables f=target variables f) :
    ∀i∈variables, no i=!(yes i) := by
  have hcols : selectedDigits yes no slacks variables f=targetDigits variables f := by
    apply value_injective_of_bounded
      (by simp [selectedDigits,targetDigits,variableDigits,clauseDigits_length yes no hlen])
      (selectedDigits_bounded yes no variables hf slacks) (targetDigits_bounded variables f)
    exact (selectedWeight_eq_value yes no hnd hc hlen).symm.trans he
  have hh := append_eq_parts (by simpa using clauseDigits_length yes no hlen) hcols
  exact variable_complement hh.2

/-- The previous decision-only empty-CNF YES instance has three target subsets. -/
theorem old_empty_instance_multiplicity :
    ([(true,false,false),(false,true,false),(false,false,true)].length=3) ∧
    (∀a b c : Bool, choose [1,1,1] [a,b,c]=1 ↔
      (a=true ∧ b=false ∧ c=false) ∨ (a=false ∧ b=true ∧ c=false) ∨
      (a=false ∧ b=false ∧ c=true)) := by
  constructor
  · rfl
  · intro a b c
    cases a <;> cases b <;> cases c <;> decide

/-- A genuinely unique target subset is available if an empty-instance
special case is used. The new Python constructor instead forces one dummy bit. -/
theorem unique_empty_instance (a b c : Bool) :
    choose [1,2,6] [a,b,c]=3 ↔ a=true ∧ b=true ∧ c=false := by
  cases a <;> cases b <;> cases c <;> decide

end ConvexUnfolding.CountingSource
