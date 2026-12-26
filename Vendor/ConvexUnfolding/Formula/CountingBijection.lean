module

public import ConvexUnfolding.Formula.CountingSource

/-!
# A bijection with actual indexed subset solutions

Copyright (c) 2026 Robert D. Barish. Apache-2.0.

The finite assignment convention fixes every variable outside the declared
range to false. Variables inside the range, including unused variables, are
counted independently. The target witnesses are ordinary Boolean lists, with
one selector for every actual scalar weight. No quotient of target witnesses
or multiplicity hypothesis is used.

This module concerns the source stage only. It proves no statement about the
number of geometric unfoldings.
-/

@[expose] public section

namespace ConvexUnfolding.CountingSource

open Complexity.SAT ConvexUnfolding.Radix ConvexUnfolding.SATEncoding
  ConvexUnfolding.SATWeights ConvexUnfolding.FiniteSum

/-- An explicit two-sided bijection, without a cardinality-library dependency. -/
structure SolutionBijection (α : Type) (β : Type) where
  forward : α → β
  backward : β → α
  backward_forward : ∀a, backward (forward a)=a
  forward_backward : ∀b, forward (backward b)=b

/-- Exactly the assignments of the declared finite variable set. -/
def FiniteSatSolution (n : Nat) (f : CNF) :=
  {a : Assignment // (∀i, n≤i → a i=false) ∧ evalCNF a f=true}

/-- One selector for each indexed weight, with no ignored trailing entries. -/
def IndexedSubsetSolution (weights : List Nat) (T : Nat) :=
  {bits : List Bool // bits.length=weights.length ∧ choose weights bits=T}

def assignmentRows (variables : List Nat) (a : Assignment) : List Slack :=
  variables.map (fun i => (!(a i),a i))

def assignmentBits (variables : List Nat) (a : Assignment) (slacks : List Slack) : List Bool :=
  pairBits (assignmentRows variables a ++ slacks)

def Represents (variables : List Nat) (f : CNF) (a : Assignment) (bits : List Bool) : Prop :=
  ∃s : List Slack, s.length=f.length ∧ bits=assignmentBits variables a s

theorem pairBits_injective {a b : List Slack} (h : pairBits a=pairBits b) : a=b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons x xs => simp [pairBits] at h
  | cons x xs ih =>
      cases b with
      | nil => simp [pairBits] at h
      | cons y ys =>
          have hp := List.cons.inj h
          have hq := List.cons.inj hp.2
          have he : x=y := Prod.ext hp.1 hq.1
          rw [he,ih hq.2]

theorem assignmentBits_length (variables : List Nat) (f : CNF) (a : Assignment)
    {s : List Slack} (hs : s.length=f.length) :
    (assignmentBits variables a s).length=(rawWeights variables f).length := by
  simp [assignmentBits,assignmentRows,pairBits_length,rawWeights,pairWeights_length,
    rawRows,truthRows,slackRows_length,hs]

theorem assignmentBits_weight (variables : List Nat) (f : CNF) (a : Assignment)
    {s : List Slack} (hs : s.length=f.length) :
    choose (rawWeights variables f) (assignmentBits variables a s)=
      selectedWeight a (fun i => !(a i)) s variables f := by
  rw [rawWeights,assignmentBits,choose_pairs,rawRows,
    pairValue_append (by simp [assignmentRows,truthRows]),truthRows,assignmentRows,
    pairValue_maps,pairValue_slackRows hs]
  simp [selectedWeight,Nat.add_comm]

theorem scalar_solution_satisfies (variables : List Nat) (hnd : variables.Nodup)
    (f : CNF) (hf : IsThreeCNF f) (hc : Covers variables f)
    (yes no : Selection) (s : List Slack) (hs : s.length=f.length)
    (he : selectedWeight yes no s variables f=target variables f) :
    evalCNF yes f=true := by
  have hcols : selectedDigits yes no s variables f=targetDigits variables f := by
    apply value_injective_of_bounded
      (by simp [selectedDigits,targetDigits,variableDigits,clauseDigits_length yes no hs])
      (selectedDigits_bounded yes no variables hf s) (targetDigits_bounded variables f)
    exact (selectedWeight_eq_value yes no hnd hc hs).symm.trans he
  have hh := append_eq_parts (by simpa using clauseDigits_length yes no hs) hcols
  have hcomp := variable_complement hh.2
  have hp := clauseDigits_positive hs hh.1
  apply List.all_eq_true.mpr
  intro c hcf
  apply (count_assignment_pos_iff yes c).mp
  rw [← countSelected_congr_assignment hcomp (hc c hcf)]
  exact hp c hcf

/-- Decompose every actual scalar subset witness; no truth-row selection is
assumed complementary in the input. -/
theorem raw_solution_representation (variables : List Nat) (hnd : variables.Nodup)
    (f : CNF) (hf : IsThreeCNF f) (hc : Covers variables f)
    (bits : IndexedSubsetSolution (rawWeights variables f) (target variables f)) :
    ∃a : Assignment, evalCNF a f=true ∧ Represents variables f a bits.val := by
  obtain ⟨pairs,hpairs,hflat⟩ := bits_group
    (bits.property.1.trans (pairWeights_length (rawRows variables f)))
  have hsum : pairValue (rawRows variables f) pairs=target variables f := by
    rw [← choose_pairs, hflat]
    exact bits.property.2
  have hs : pairs.length=variables.length+f.length := by
    simpa [rawRows,truthRows,slackRows_length] using hpairs
  obtain ⟨rows,s,hrows,hlen,hparts⟩ := list_split hs
  obtain ⟨no,yes,hfunctions⟩ := choices_as_functions hnd hrows
  rw [hparts,rawRows,pairValue_append (by simpa [truthRows] using hrows),
    ← hfunctions,truthRows,pairValue_maps,pairValue_slackRows hlen] at hsum
  have he : selectedWeight yes no s variables f=target variables f := by
    simpa [selectedWeight,Nat.add_comm] using hsum
  have hcomp := scalar_solution_forces_complement variables hnd f hf hc yes no s hlen he
  have heq : variables.map (fun i => (no i,yes i))=assignmentRows variables yes := by
    apply List.map_congr_left
    intro i hi
    simp [hcomp i hi]
  refine ⟨yes,scalar_solution_satisfies variables hnd f hf hc yes no s hlen he,s,hlen,?_⟩
  rw [← hflat,hparts,← hfunctions,heq]
  rfl

theorem represents_same_bits (variables : List Nat) (f : CNF) (a b : Assignment)
    (bits : List Bool) (ha : Represents variables f a bits)
    (hb : Represents variables f b bits) : ∀i∈variables, a i=b i := by
  obtain ⟨s,hs,he⟩ := ha
  obtain ⟨t,ht,hf⟩ := hb
  have hp := pairBits_injective (he.symm.trans hf)
  have hh := (List.append_inj hp (by simp [assignmentRows])).1
  intro i hi
  have hpair := List.map_inj_left.mp hh i hi
  exact congrArg Prod.snd hpair

theorem represented_solution_unique (variables : List Nat) (hnd : variables.Nodup)
    (f : CNF) (hf : IsThreeCNF f) (hc : Covers variables f)
    (a : Assignment) (ha : evalCNF a f=true)
    (b c : IndexedSubsetSolution (rawWeights variables f) (target variables f))
    (hb : Represents variables f a b.val) (hc' : Represents variables f a c.val) : b=c := by
  obtain ⟨s,hs,he⟩ := hb
  obtain ⟨t,ht,hf'⟩ := hc'
  have hws : selectedWeight a (fun i => !(a i)) s variables f=target variables f := by
    rw [← assignmentBits_weight variables f a hs,← he]
    exact b.property.2
  have hwt : selectedWeight a (fun i => !(a i)) t variables f=target variables f := by
    rw [← assignmentBits_weight variables f a ht,← hf']
    exact c.property.2
  obtain ⟨r,hr,hwr,hu⟩ := satisfying_assignment_unique_scalar_extension variables hnd f hf hc a ha
  have hst : s=t := (hu s hs hws).trans (hu t ht hwt).symm
  apply Subtype.ext
  rw [he,hf',hst]

def truncateAssignment (n : Nat) (a : Assignment) : Assignment :=
  fun i => if i<n then a i else false

theorem evalClause_congr_on_variables (a b : Assignment) (c : Clause)
    (h : ∀l∈c, a l.var=b l.var) : evalClause a c=evalClause b c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
      have hl := h l (by simp)
      have ht : ∀k∈c, a k.var=b k.var := by intro k hk; exact h k (by simp [hk])
      simp only [evalClause_cons,evalLiteral,hl,ih ht]

theorem evalCNF_congr_on_variables (variables : List Nat) (f : CNF)
    (hc : Covers variables f) (a b : Assignment) (h : ∀i∈variables, a i=b i) :
    evalCNF a f=evalCNF b f := by
  induction f with
  | nil => rfl
  | cons c f ih =>
      have hhead : evalClause a c=evalClause b c := by
        apply evalClause_congr_on_variables
        intro l hl
        exact h l.var (hc c (by simp) l hl)
      have htail : Covers variables f := by
        intro d hd l hl
        exact hc d (by simp [hd]) l hl
      simp only [evalCNF_cons,hhead,ih htail]

theorem represents_congr (variables : List Nat) (f : CNF) (a b : Assignment)
    (bits : List Bool) (he : ∀i∈variables, a i=b i)
    (h : Represents variables f a bits) : Represents variables f b bits := by
  obtain ⟨s,hs,hbits⟩ := h
  refine ⟨s,hs,hbits.trans ?_⟩
  have hr : assignmentRows variables a=assignmentRows variables b := by
    apply List.map_congr_left
    intro i hi
    simp [he i hi]
  simp [assignmentBits,hr]

theorem finite_solution_same_bits (n : Nat) (f : CNF) (a b : FiniteSatSolution n f)
    (bits : List Bool) (ha : Represents (List.range n) f a.val bits)
    (hb : Represents (List.range n) f b.val bits) : a=b := by
  apply Subtype.ext
  funext i
  by_cases hi : i<n
  · exact represents_same_bits (List.range n) f a.val b.val bits ha hb i (List.mem_range.mpr hi)
  · have hge : n≤i := by omega
    rw [a.property.1 i hge,b.property.1 i hge]

theorem finite_raw_solution_representation (n : Nat) (f : CNF) (hf : IsThreeCNF f)
    (hc : Covers (List.range n) f)
    (bits : IndexedSubsetSolution (rawWeights (List.range n) f) (target (List.range n) f)) :
    ∃a : FiniteSatSolution n f, Represents (List.range n) f a.val bits.val := by
  obtain ⟨a,ha,hr⟩ := raw_solution_representation (List.range n) List.nodup_range f hf hc bits
  have htr : ∀i∈List.range n, a i=truncateAssignment n a i := by
    intro i hi
    simp [truncateAssignment,List.mem_range.mp hi]
  have hsat : evalCNF (truncateAssignment n a) f=true :=
    (evalCNF_congr_on_variables (List.range n) f hc a _ htr).symm.trans ha
  refine ⟨⟨truncateAssignment n a,?_,hsat⟩,
    represents_congr (List.range n) f a _ bits.val htr hr⟩
  intro i hi
  simp [truncateAssignment,Nat.not_lt.mpr hi]

/-- Every declared finite satisfying assignment has exactly one actual raw
weight witness, and every weight witness is obtained this way. -/
theorem finite_sat_raw_bijection (n : Nat) (f : CNF) (hf : IsThreeCNF f)
    (hc : Covers (List.range n) f) :
    Nonempty (SolutionBijection (FiniteSatSolution n f)
      (IndexedSubsetSolution (rawWeights (List.range n) f) (target (List.range n) f))) := by
  classical
  let A := FiniteSatSolution n f
  let B := IndexedSubsetSolution (rawWeights (List.range n) f) (target (List.range n) f)
  have hab : ∀a : A, ∃b : B, Represents (List.range n) f a.val b.val := by
    intro a
    obtain ⟨s,hs,hw,hu⟩ := satisfying_assignment_unique_scalar_extension
      (List.range n) List.nodup_range f hf hc a.val a.property.2
    exact ⟨⟨assignmentBits (List.range n) a.val s,
      assignmentBits_length (List.range n) f a.val hs,
      (assignmentBits_weight (List.range n) f a.val hs).trans hw⟩,s,hs,rfl⟩
  have hba : ∀b : B, ∃a : A, Represents (List.range n) f a.val b.val :=
    finite_raw_solution_representation n f hf hc
  let forward : A → B := fun a => Classical.choose (hab a)
  let backward : B → A := fun b => Classical.choose (hba b)
  have hfwd : ∀a : A, Represents (List.range n) f a.val (forward a).val :=
    fun a => Classical.choose_spec (hab a)
  have hbwd : ∀b : B, Represents (List.range n) f (backward b).val b.val :=
    fun b => Classical.choose_spec (hba b)
  refine ⟨⟨forward,backward,?_,?_⟩⟩
  · intro a
    exact finite_solution_same_bits n f _ _ _ (hbwd (forward a)) (hfwd a)
  · intro b
    exact represented_solution_unique (List.range n) List.nodup_range f hf hc
      (backward b).val (backward b).property.2 _ _ (hfwd (backward b)) (hbwd b)

end ConvexUnfolding.CountingSource
