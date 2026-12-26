module

public import ConvexUnfolding.Polyhedron.AnalyticCircuit

/-!
# Literal straight-line rational circuits with proved interpretation

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Instructions use ordinary previous-register indices. A successful run builds
the literal expression and its annotation together, reusing intermediate
values. The semantic proof is independent of any numerical trace producer.
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionC.DividedDifference
open ConvexUnfolding.SectionC.AnalyticCircuit
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)

inductive Instruction where
  | constant (q : Rat)
  | parameter
  | negate (a : Nat)
  | add (a b : Nat)
  | multiply (a b : Nat)
  | inverse (a : Nat)
  deriving Repr, DecidableEq

structure Node where
  expression : Expr
  annotation : Annotation
  deriving Repr

def instruction (env : List Node) : Instruction → Option Node
  | .constant q => some ⟨.const q,Annotation.constant q⟩
  | .parameter => some ⟨.param,Annotation.parameter⟩
  | .negate a => do
      let a ← env[a]?
      return ⟨.neg a.expression,a.annotation.neg⟩
  | .add a b => do
      let a ← env[a]?
      let b ← env[b]?
      return ⟨.add a.expression b.expression,a.annotation.add b.annotation⟩
  | .multiply a b => do
      let a ← env[a]?
      let b ← env[b]?
      return ⟨.mul a.expression b.expression,a.annotation.mul b.annotation⟩
  | .inverse a => do
      let a ← env[a]?
      if a.annotation.jet.value=0 then none
      else some ⟨.inv a.expression,a.annotation.inv⟩

def run : List Node → List Instruction → Option (List Node)
  | env,[] => some env
  | env,i::is => do run (env++[← instruction env i]) is

def Node.Correct (n : Node) : Prop := annotate n.expression=some n.annotation

theorem instruction_correct (env : List Node) (i : Instruction) (n : Node)
    (he : ∀ e, e∈env → e.Correct) (hn : instruction env i=some n) : n.Correct := by
  cases i with
  | constant q => cases Option.some.inj hn; rfl
  | parameter => cases Option.some.inj hn; rfl
  | negate j =>
    unfold instruction at hn
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp hn
    cases Option.some.inj h
    have hc : annotate a.expression=some a.annotation := he a (List.mem_of_getElem? ha)
    simp [Node.Correct,annotate,hc]
  | add j k =>
    unfold instruction at hn
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp hn
    obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    have hc : annotate a.expression=some a.annotation := he a (List.mem_of_getElem? ha)
    have hd : annotate b.expression=some b.annotation := he b (List.mem_of_getElem? hb)
    simp [Node.Correct,annotate,hc,hd]
  | multiply j k =>
    unfold instruction at hn
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp hn
    obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    have hc : annotate a.expression=some a.annotation := he a (List.mem_of_getElem? ha)
    have hd : annotate b.expression=some b.annotation := he b (List.mem_of_getElem? hb)
    simp [Node.Correct,annotate,hc,hd]
  | inverse j =>
    unfold instruction at hn
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp hn
    split at h
    next => simp at h
    next hz =>
      cases Option.some.inj h
      have hc : annotate a.expression=some a.annotation := he a (List.mem_of_getElem? ha)
      simp [Node.Correct,annotate,hc,hz]

theorem run_correct (env : List Node) (p : List Instruction) (out : List Node)
    (he : ∀ e, e∈env → e.Correct) (hr : run env p=some out) :
    ∀ e, e∈out → e.Correct := by
  induction p generalizing env with
  | nil => cases Option.some.inj hr; exact he
  | cons i is ih =>
    unfold run at hr
    obtain ⟨n,hn,hr⟩ := Option.bind_eq_some_iff.mp hr
    apply ih (env++[n]) ?_ hr
    intro e he'
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he'
    rcases he' with h | rfl
    · exact he e h
    · exact instruction_correct env i e he hn

/-- Every output of the literal program has the proved original-domain bounds. -/
theorem run_sound (p : List Instruction) (out : List Node) (hr : run [] p=some out) :
    ∀ e, e∈out → Sound e.expression e.annotation := by
  intro e he
  exact annotate_sound _ _ (run_correct [] p out (by simp) hr e he)

/-- The independent exact first-jet interpreter used for finite base checking. -/
def jetInstruction (env : List Jet) : Instruction → Option Jet
  | .constant q => some (Jet.constant q)
  | .parameter => some Jet.parameter
  | .negate a => do return (← env[a]?).neg
  | .add a b => do return (← env[a]?).add (← env[b]?)
  | .multiply a b => do return (← env[a]?).mul (← env[b]?)
  | .inverse a => do
      let a ← env[a]?
      if a.value=0 then none else some a.inv

def jetRun : List Jet → List Instruction → Option (List Jet)
  | env,[] => some env
  | env,i::is => do jetRun (env++[← jetInstruction env i]) is

theorem jetRun_append (env : List Jet) (p q : List Instruction) :
    jetRun env (p++q)=(do jetRun (← jetRun env p) q) := by
  induction p generalizing env with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append,jetRun]
    cases h : jetInstruction env i with
    | none => rfl
    | some j => exact ih (env++[j])

def nodeJet (n : Node) : Jet := n.annotation.jet

theorem instruction_jet_lift (env : List Node) (i : Instruction) (j : Jet)
    (hj : jetInstruction (env.map nodeJet) i=some j) :
    ∃ n, instruction env i=some n ∧ nodeJet n=j := by
  cases i with
  | constant q => cases Option.some.inj hj; exact ⟨_,rfl,rfl⟩
  | parameter => cases Option.some.inj hj; exact ⟨_,rfl,rfl⟩
  | negate k =>
    unfold jetInstruction at hj
    obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp hj
    rw [List.getElem?_map] at ha
    obtain ⟨n,hn,han⟩ := Option.map_eq_some_iff.mp ha
    subst a
    cases Option.some.inj he
    refine ⟨⟨.neg n.expression,n.annotation.neg⟩,?_,rfl⟩
    simp [instruction,hn]
  | add k l =>
    unfold jetInstruction at hj
    obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp hj
    obtain ⟨b,hb,he⟩ := Option.bind_eq_some_iff.mp he
    rw [List.getElem?_map] at ha hb
    obtain ⟨na,hna,han⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨nb,hnb,hbn⟩ := Option.map_eq_some_iff.mp hb
    subst a; subst b
    cases Option.some.inj he
    refine ⟨⟨.add na.expression nb.expression,na.annotation.add nb.annotation⟩,?_,rfl⟩
    simp [instruction,hna,hnb]
  | multiply k l =>
    unfold jetInstruction at hj
    obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp hj
    obtain ⟨b,hb,he⟩ := Option.bind_eq_some_iff.mp he
    rw [List.getElem?_map] at ha hb
    obtain ⟨na,hna,han⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨nb,hnb,hbn⟩ := Option.map_eq_some_iff.mp hb
    subst a; subst b
    cases Option.some.inj he
    refine ⟨⟨.mul na.expression nb.expression,na.annotation.mul nb.annotation⟩,?_,rfl⟩
    simp [instruction,hna,hnb]
  | inverse k =>
    unfold jetInstruction at hj
    obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp hj
    rw [List.getElem?_map] at ha
    obtain ⟨n,hn,han⟩ := Option.map_eq_some_iff.mp ha
    subst a
    split at he
    next => simp at he
    next hz =>
      cases Option.some.inj he
      refine ⟨⟨.inv n.expression,n.annotation.inv⟩,?_,rfl⟩
      simp [instruction,hn,nodeJet] at hz ⊢
      exact hz

theorem run_jet_lift (env : List Node) (p : List Instruction) (js : List Jet)
    (hj : jetRun (env.map nodeJet) p=some js) :
    ∃ out, run env p=some out ∧ out.map nodeJet=js := by
  induction p generalizing env with
  | nil =>
    cases Option.some.inj hj
    exact ⟨env,rfl,rfl⟩
  | cons i is ih =>
    unfold jetRun at hj
    obtain ⟨j,hj0,hjt⟩ := Option.bind_eq_some_iff.mp hj
    obtain ⟨n,hn,hnj⟩ := instruction_jet_lift env i j hj0
    have hjt' : jetRun ((env++[n]).map nodeJet) is=some js := by
      simpa only [List.map_append,List.map_cons,List.map_nil,hnj] using hjt
    obtain ⟨out,hout,hoj⟩ := ih (env++[n]) hjt'
    exact ⟨out,by simp [run,hn,hout],hoj⟩

/-- A producer may propose arithmetic trace entries. The checker recomputes
EACH instruction and accepts only exact equality of its two rational coefficients. -/
def checkTrace : List Jet → List Instruction → List Jet → Bool
  | _,[],[] => true
  | env,i::is,t::ts =>
      match jetInstruction env i with
      | none => false
      | some j => if j.value=t.value ∧ j.slope=t.slope then checkTrace (env++[t]) is ts else false
  | _,_,_ => false

theorem jet_ext (a b : Jet) (hv : a.value=b.value) (hd : a.slope=b.slope) : a=b := by
  cases a; cases b; cases hv; cases hd; rfl

theorem trace_sound (env : List Jet) (p : List Instruction) (trace : List Jet)
    (ht : checkTrace env p trace=true) : jetRun env p=some (env++trace) := by
  induction p generalizing env trace with
  | nil => cases trace <;> simp [checkTrace] at ht ⊢; rfl
  | cons i is ih =>
    cases trace with
    | nil => simp [checkTrace] at ht
    | cons t ts =>
      unfold checkTrace at ht
      cases hj : jetInstruction env i with
      | none => simp [hj] at ht
      | some j =>
        simp only [hj] at ht
        split at ht
        next hjeq =>
          have he := jet_ext j t hjeq.1 hjeq.2
          subst j
          have hh := ih (env++[t]) ts ht
          simpa [jetRun,hj,List.append_assoc] using hh
        next => simp at ht

end ConvexUnfolding.SectionC.CircuitProgram
