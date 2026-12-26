module

public import ConvexUnfolding.Polyhedron.MacroCircuitLift
public import ConvexUnfolding.Polyhedron.PointwiseEvaluation
import Lean.Elab.Tactic.Omega

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. Ordinary-value register equations for the actual literal circuit.
The actual successful execution determines the equations; no arithmetic
correctness field is supplied by a proposed trace or pattern certificate. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroDependencyLayout
open CircuitProgram MacroCircuitLift PointwiseEvaluation

def Extends (small large : List Node) : Prop :=
  ∀ (i : Nat) (n : Node), small[i]?=some n → large[i]?=some n

theorem extends_append (env tail : List Node) : Extends env (env++tail) := by
  intro i n hi
  have hlt := (List.getElem?_eq_some_iff.mp hi).choose
  rw [List.getElem?_append_left hlt,hi]

theorem extends_trans {a b c : List Node} (hab : Extends a b) (hbc : Extends b c) :
    Extends a c := fun i n hi => hbc i n (hab i n hi)

theorem run_append_result (env : List Node) (p : List Instruction) (out : List Node)
    (hr : run env p=some out) : ∃tail, out=env++tail := by
  induction p generalizing env with
  | nil => cases Option.some.inj hr; exact ⟨[],by simp⟩
  | cons i is ih =>
    unfold run at hr
    obtain ⟨n,hn,ht⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨tail,he⟩ := ih (env++[n]) ht
    exact ⟨n::tail,by simpa only [List.append_assoc,List.singleton_append] using he⟩

theorem run_extends (env : List Node) (p : List Instruction) (out : List Node)
    (hr : run env p=some out) : Extends env out := by
  obtain ⟨tail,rfl⟩ := run_append_result env p out hr
  exact extends_append env tail

theorem run_length (env : List Node) (p : List Instruction) (out : List Node)
    (hr : run env p=some out) : out.length=env.length+p.length := by
  induction p generalizing env with
  | nil => cases Option.some.inj hr; simp
  | cons i is ih =>
    unfold run at hr
    obtain ⟨n,hn,ht⟩ := Option.bind_eq_some_iff.mp hr
    have h := ih (env++[n]) ht
    simp only [List.length_append,List.length_cons,List.length_nil] at h ⊢
    omega

theorem instruction_extends (env out : List Node) (i : Instruction) (n : Node)
    (he : Extends env out) (hi : instruction env i=some n) :
    instruction out i=some n := by
  cases i with
  | constant q => exact hi
  | parameter => exact hi
  | negate a =>
    unfold instruction at hi ⊢
    obtain ⟨x,hx,hn⟩ := Option.bind_eq_some_iff.mp hi
    simp only [he a x hx]
    exact hn
  | add a b =>
    unfold instruction at hi ⊢
    obtain ⟨x,hx,ht⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨y,hy,hn⟩ := Option.bind_eq_some_iff.mp ht
    simp only [he a x hx,he b y hy]
    exact hn
  | multiply a b =>
    unfold instruction at hi ⊢
    obtain ⟨x,hx,ht⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨y,hy,hn⟩ := Option.bind_eq_some_iff.mp ht
    simp only [he a x hx,he b y hy]
    exact hn
  | inverse a =>
    unfold instruction at hi ⊢
    obtain ⟨x,hx,hn⟩ := Option.bind_eq_some_iff.mp hi
    simp only [he a x hx]
    exact hn

/-- Every actual emitted register satisfies its own instruction against the
final environment. Later appends preserve all earlier operand references. -/
theorem run_instruction_layout (env : List Node) (p : List Instruction) (out : List Node)
    (hr : run env p=some out) :
    ∀ i ins, p[i]?=some ins → instruction out ins=out[env.length+i]? := by
  induction p generalizing env with
  | nil => intro i ins hi; simp at hi
  | cons head tail ih =>
    unfold run at hr
    obtain ⟨n,hn,ht⟩ := Option.bind_eq_some_iff.mp hr
    have he : Extends (env++[n]) out := run_extends _ _ _ ht
    have henv := extends_trans (extends_append env [n]) he
    intro i ins hi
    cases i with
    | zero =>
      have hins : head=ins := by simpa using hi
      subst ins
      have hlast : (env++[n])[env.length]?=some n := by
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp
      simpa using (instruction_extends env out head n henv hn).trans (he _ n hlast).symm
    | succ i =>
      have hi' : tail[i]?=some ins := by simpa using hi
      have h := ih (env++[n]) ht i ins hi'
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

def numericInstruction (u : Rat) (V : Nat → Rat) : Instruction → Rat
  | .constant q => q
  | .parameter => u
  | .negate a => -(V a)
  | .add a b => V a+V b
  | .multiply a b => V a*V b
  | .inverse a => 1/V a

theorem instruction_numeric (u : Rat) (env : List Node) (ins : Instruction) (n : Node)
    (hi : instruction env ins=some n) :
    value u n.expression=numericInstruction u (fun j => value u (expressionAt env j)) ins := by
  cases ins with
  | constant q => cases Option.some.inj hi; rfl
  | parameter => cases Option.some.inj hi; rfl
  | negate a =>
    unfold instruction at hi
    obtain ⟨x,hx,hn⟩ := Option.bind_eq_some_iff.mp hi
    cases Option.some.inj hn
    simp [numericInstruction,expressionAt,hx,value]
  | add a b =>
    unfold instruction at hi
    obtain ⟨x,hx,ht⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨y,hy,hn⟩ := Option.bind_eq_some_iff.mp ht
    cases Option.some.inj hn
    simp [numericInstruction,expressionAt,hx,hy,value]
  | multiply a b =>
    unfold instruction at hi
    obtain ⟨x,hx,ht⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨y,hy,hn⟩ := Option.bind_eq_some_iff.mp ht
    cases Option.some.inj hn
    simp [numericInstruction,expressionAt,hx,hy,value]
  | inverse a =>
    unfold instruction at hi
    obtain ⟨x,hx,hn⟩ := Option.bind_eq_some_iff.mp hi
    split at hn
    next => simp at hn
    next hz =>
      cases Option.some.inj hn
      simp [numericInstruction,expressionAt,hx,value]

theorem run_numeric_layout (u : Rat) (p : List Instruction) (env : List Node)
    (hr : run [] p=some env) :
    ∀ i ins, p[i]?=some ins →
      value u (expressionAt env i)=
        numericInstruction u (fun j => value u (expressionAt env j)) ins := by
  intro i ins hi
  have hl : env.length=p.length := by simpa using run_length [] p env hr
  have hlt : i<env.length := by rw [hl]; exact (List.getElem?_eq_some_iff.mp hi).choose
  have hins : instruction env ins=env[i]? := by
    simpa using run_instruction_layout [] p env hr i ins hi
  cases hn : env[i]? with
  | none => have hge := List.getElem?_eq_none_iff.mp hn; omega
  | some n =>
    rw [hn] at hins
    simpa [expressionAt,hn] using instruction_numeric u env ins n hins

end ConvexUnfolding.SectionC.MacroDependencyLayout
