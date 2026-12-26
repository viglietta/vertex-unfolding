module

public import ConvexUnfolding.Polyhedron.LiteralBodyCertificate
public import ConvexUnfolding.Polyhedron.PointwiseStellarAlgebra

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Ordinary partial evaluation of literal circuits and exact pointwise values. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.PointwiseEvaluation
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open ConvexUnfolding.SectionC.DividedDifference
open ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.LiteralStellarBirth

/-- Total arithmetic is a specification of values; DefinedAt checks every inverse. -/
def value (u : Rat) : Expr → Rat
  | .const q => q
  | .param => u
  | .neg e => -(value u e)
  | .add e f => value u e+value u f
  | .mul e f => value u e*value u f
  | .inv e => 1/value u e

def DefinedAt (u : Rat) : Expr → Prop
  | .const _ => True
  | .param => True
  | .neg e => DefinedAt u e
  | .add e f => DefinedAt u e ∧ DefinedAt u f
  | .mul e f => DefinedAt u e ∧ DefinedAt u f
  | .inv e => DefinedAt u e ∧ value u e≠0

theorem value_const (u q : Rat) : value u (.const q)=q := rfl
theorem value_param (u : Rat) : value u .param=u := rfl
theorem value_neg (u : Rat) (e : Expr) : value u (-e)= -(value u e) := rfl
theorem value_add (u : Rat) (e f : Expr) : value u (e+f)=value u e+value u f := rfl
theorem value_mul (u : Rat) (e f : Expr) : value u (e*f)=value u e*value u f := rfl
theorem value_sub (u : Rat) (e f : Expr) : value u (e-f)=value u e-value u f := by
  change value u e + -value u f=value u e-value u f
  grind

theorem value_div (u : Rat) (e f : Expr) : value u (e/f)=value u e/value u f := by
  change value u e*(1/value u f)=value u e/value u f
  grind

theorem value_zero (u : Rat) : value u (0:Expr)=0 := rfl
theorem value_one (u : Rat) : value u (1:Expr)=1 := rfl
theorem value_two (u : Rat) : value u (2:Expr)=2 := rfl
theorem value_four (u : Rat) : value u (4:Expr)=4 := rfl

theorem defined_neg (u : Rat) (e : Expr) : DefinedAt u (-e) ↔ DefinedAt u e := Iff.rfl
theorem defined_add (u : Rat) (e f : Expr) :
    DefinedAt u (e+f) ↔ DefinedAt u e ∧ DefinedAt u f := Iff.rfl
theorem defined_mul (u : Rat) (e f : Expr) :
    DefinedAt u (e*f) ↔ DefinedAt u e ∧ DefinedAt u f := Iff.rfl
theorem defined_sub (u : Rat) (e f : Expr) :
    DefinedAt u (e-f) ↔ DefinedAt u e ∧ DefinedAt u f := Iff.rfl
theorem defined_div (u : Rat) (e f : Expr) :
    DefinedAt u (e/f) ↔ DefinedAt u e ∧ DefinedAt u f ∧ value u f≠0 := Iff.rfl

theorem defined_eval (u : Rat) (e : Expr) (hs : DefinedAt u e) : e.eval u=some (value u e) := by
  induction e with
  | const q => rfl
  | param => rfl
  | neg e ih => simp [Expr.eval,value,ih hs]
  | add e f ihe ihf => simp [Expr.eval,value,ihe hs.1,ihf hs.2]
  | mul e f ihe ihf => simp [Expr.eval,value,ihe hs.1,ihf hs.2]
  | inv e ih => simp [Expr.eval,value,ih hs.1,hs.2]

theorem eval_defined (u : Rat) (e : Expr) (v : Rat) (hv : e.eval u=some v) :
    DefinedAt u e ∧ value u e=v := by
  induction e generalizing v with
  | const q => cases Option.some.inj hv; exact ⟨True.intro,rfl⟩
  | param => cases Option.some.inj hv; exact ⟨True.intro,rfl⟩
  | neg e ih =>
    unfold Expr.eval at hv
    obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp hv
    cases Option.some.inj he
    obtain ⟨hs,ht⟩ := ih a ha
    exact ⟨hs,by simp [value,ht]⟩
  | add e f ihe ihf =>
    unfold Expr.eval at hv
    obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨b,hb,he⟩ := Option.bind_eq_some_iff.mp he
    cases Option.some.inj he
    obtain ⟨hs,ht⟩ := ihe a ha
    obtain ⟨hfs,hft⟩ := ihf b hb
    exact ⟨⟨hs,hfs⟩,by simp [value,ht,hft]⟩
  | mul e f ihe ihf =>
    unfold Expr.eval at hv
    obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨b,hb,he⟩ := Option.bind_eq_some_iff.mp he
    cases Option.some.inj he
    obtain ⟨hs,ht⟩ := ihe a ha
    obtain ⟨hfs,hft⟩ := ihf b hb
    exact ⟨⟨hs,hfs⟩,by simp [value,ht,hft]⟩
  | inv e ih =>
    unfold Expr.eval at hv
    obtain ⟨a,ha,he⟩ := Option.bind_eq_some_iff.mp hv
    split at he
    next => simp at he
    next hz =>
      cases Option.some.inj he
      obtain ⟨hs,ht⟩ := ih a ha
      exact ⟨⟨hs,by rw [ht]; exact hz⟩,by simp [value,ht]⟩

def _root_.ConvexUnfolding.SectionC.ExprSafety.E3.value (p : E3) (u : Rat) : Q3 :=
  ⟨PointwiseEvaluation.value u p.x,PointwiseEvaluation.value u p.y,PointwiseEvaluation.value u p.z⟩
def _root_.ConvexUnfolding.SectionC.ExprSafety.E3.DefinedAt (p : E3) (u : Rat) : Prop :=
  PointwiseEvaluation.DefinedAt u p.x ∧ PointwiseEvaluation.DefinedAt u p.y ∧ PointwiseEvaluation.DefinedAt u p.z

theorem E3.sub_value (p q : E3) (u : Rat) : (p.sub q).value u=sub3 (p.value u) (q.value u) := by
  apply q3_ext <;> simp only [E3.sub,E3.value,value_sub,sub3]

def _root_.ConvexUnfolding.SectionC.LiteralStellarBirth.EFacet.value (f : EFacet) (u : Rat) : PointwiseStellarAlgebra.Facet :=
  ⟨f.p0.value u,f.p1.value u,f.p2.value u,f.normal.value u⟩
def _root_.ConvexUnfolding.SectionC.LiteralStellarBirth.EFacet.DefinedAt (f : EFacet) (u : Rat) : Prop :=
  f.p0.DefinedAt u ∧ f.p1.DefinedAt u ∧ f.p2.DefinedAt u ∧ f.normal.DefinedAt u

theorem area_value (f : EFacet) (u : Rat) :
    value u (area f)=PointwiseStellarAlgebra.area (f.value u) := by
  unfold area PointwiseStellarAlgebra.area PointwiseStellarAlgebra.det EFacet.value E3.value E3.sub
  simp only [value_sub,value_div,value_mul]

theorem physicalArea_value (f : EFacet) (u : Rat) :
    value u (LiteralBodyCertificate.physicalArea f)=PointwiseStellarAlgebra.area (f.value u)/2 := by
  unfold LiteralBodyCertificate.physicalArea PointwiseStellarAlgebra.area PointwiseStellarAlgebra.det
    EFacet.value E3.value E3.sub
  simp only [value_sub,value_div,value_mul,value_two]
  grind

/-- Generate the defining equation in its owning module, so every importer
reuses exactly the same stored kernel body. No evaluator definition or theorem
statement is changed by this explicit owner-equation reference. -/
def shared_definedAt_equation := @DefinedAt.eq_def

end ConvexUnfolding.SectionC.PointwiseEvaluation
