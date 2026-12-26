module

public import ConvexUnfolding.Polyhedron.PointwiseEvaluation
public import ConvexUnfolding.Polyhedron.MacroCircuitLift

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Checked finite syntactic circuit patterns and their exact arithmetic semantics. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.CircuitPattern
open ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities (q3_ext)

/-- Ordinary total arithmetic semantics; actual nonzero divisors are supplied
separately by the proved partial-evaluation dependency theorem. -/
def instructionValue (u : Rat) (V : Nat → Rat) : Instruction → Rat
  | .constant q => q
  | .parameter => u
  | .negate a => -V a
  | .add a b => V a+V b
  | .multiply a b => V a*V b
  | .inverse a => 1/V a

def Layout (p : List Instruction) (u : Rat) (V : Nat → Rat) : Prop :=
  ∀ i ins, p[i]?=some ins → V i=instructionValue u V ins

inductive Pattern where
  | atom (index : Nat)
  | constant (q : Rat)
  | parameter
  | neg (p : Pattern)
  | add (p q : Pattern)
  | mul (p q : Pattern)
  | inv (p : Pattern)
  deriving Repr

instance : OfNat Pattern n := ⟨.constant n⟩
instance : Neg Pattern := ⟨.neg⟩
instance : Add Pattern := ⟨.add⟩
instance : Mul Pattern := ⟨.mul⟩
instance : Sub Pattern := ⟨fun p q => p + -q⟩
instance : Div Pattern := ⟨fun p q => p * .inv q⟩

def Pattern.value (u : Rat) (V : Nat → Rat) : Pattern → Rat
  | .atom i => V i
  | .constant q => q
  | .parameter => u
  | .neg p => -(p.value u V)
  | .add p q => p.value u V+q.value u V
  | .mul p q => p.value u V*q.value u V
  | .inv p => 1/p.value u V

def checkPattern (p : List Instruction) (i : Nat) : Pattern → Bool
  | .atom j => decide (i=j)
  | .constant q => match p[i]? with
      | some (.constant r) => decide (q=r)
      | _ => false
  | .parameter => match p[i]? with
      | some .parameter => true
      | _ => false
  | .neg pat => match p[i]? with
      | some (.negate j) => checkPattern p j pat
      | _ => false
  | .add a b => match p[i]? with
      | some (.add j k) => checkPattern p j a && checkPattern p k b
      | _ => false
  | .mul a b => match p[i]? with
      | some (.multiply j k) => checkPattern p j a && checkPattern p k b
      | _ => false
  | .inv pat => match p[i]? with
      | some (.inverse j) => checkPattern p j pat
      | _ => false

/-- Exact-match soundness derives each identity from the actual instruction
list. The producer cannot assert an algebraic identity as a certificate field. -/
theorem checkPattern_sound (p : List Instruction) (u : Rat) (V : Nat → Rat)
    (hL : Layout p u V) (i : Nat) (pat : Pattern) (h : checkPattern p i pat=true) :
    V i=pat.value u V := by
  induction pat generalizing i with
  | atom j => have hij := of_decide_eq_true h; cases hij; rfl
  | constant q =>
    cases hi : p[i]? with
    | none => simp [checkPattern,hi] at h
    | some ins =>
      cases ins <;> simp only [checkPattern,hi] at h
      all_goals try contradiction
      next r =>
        have he : q=r := of_decide_eq_true h
        cases he
        exact hL i (.constant q) hi
  | parameter =>
    cases hi : p[i]? with
    | none => simp [checkPattern,hi] at h
    | some ins =>
      cases ins <;> simp only [checkPattern,hi] at h
      all_goals try contradiction
      exact hL i .parameter hi
  | neg pat ih =>
    cases hi : p[i]? with
    | none => simp [checkPattern,hi] at h
    | some ins =>
      cases ins <;> simp only [checkPattern,hi] at h
      all_goals try contradiction
      next j =>
        have hj := ih j h
        have hv := hL i (.negate j) hi
        change V i= -(pat.value u V)
        change V i= -V j at hv
        rw [hv,hj]
  | add a b iha ihb =>
    cases hi : p[i]? with
    | none => simp [checkPattern,hi] at h
    | some ins =>
      cases ins <;> simp only [checkPattern,hi] at h
      all_goals try contradiction
      next j k =>
        have hm := Bool.and_eq_true_iff.mp h
        have hj := iha j hm.1
        have hk := ihb k hm.2
        have hv := hL i (.add j k) hi
        change V i=a.value u V+b.value u V
        change V i=V j+V k at hv
        rw [hv,hj,hk]
  | mul a b iha ihb =>
    cases hi : p[i]? with
    | none => simp [checkPattern,hi] at h
    | some ins =>
      cases ins <;> simp only [checkPattern,hi] at h
      all_goals try contradiction
      next j k =>
        have hm := Bool.and_eq_true_iff.mp h
        have hj := iha j hm.1
        have hk := ihb k hm.2
        have hv := hL i (.multiply j k) hi
        change V i=a.value u V*b.value u V
        change V i=V j*V k at hv
        rw [hv,hj,hk]
  | inv pat ih =>
    cases hi : p[i]? with
    | none => simp [checkPattern,hi] at h
    | some ins =>
      cases ins <;> simp only [checkPattern,hi] at h
      all_goals try contradiction
      next j =>
        have hj := ih j h
        have hv := hL i (.inverse j) hi
        change V i=1/pat.value u V
        change V i=1/V j at hv
        rw [hv,hj]

abbrev Registers := Nat×Nat×Nat

def vector (V : Nat → Rat) (r : Registers) : Q3 := ⟨V r.1,V r.2.1,V r.2.2⟩

structure P3 where
  x : Pattern
  y : Pattern
  z : Pattern
  deriving Repr

def P3.value (p : P3) (u : Rat) (V : Nat → Rat) : Q3 :=
  ⟨p.x.value u V,p.y.value u V,p.z.value u V⟩
def atoms (r : Registers) : P3 := ⟨.atom r.1,.atom r.2.1,.atom r.2.2⟩

def checkPattern3 (p : List Instruction) (r : Registers) (pat : P3) : Bool :=
  checkPattern p r.1 pat.x && checkPattern p r.2.1 pat.y && checkPattern p r.2.2 pat.z

theorem checkPattern3_sound (p : List Instruction) (u : Rat) (V : Nat → Rat)
    (hL : Layout p u V) (r : Registers) (pat : P3) (h : checkPattern3 p r pat=true) :
    vector V r=pat.value u V := by
  have h := Bool.and_eq_true_iff.mp h
  have hxy := Bool.and_eq_true_iff.mp h.1
  exact q3_ext (checkPattern_sound p u V hL r.1 pat.x hxy.1)
    (checkPattern_sound p u V hL r.2.1 pat.y hxy.2) (checkPattern_sound p u V hL r.2.2 pat.z h.2)

end ConvexUnfolding.SectionC.CircuitPattern
