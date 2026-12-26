module

public import ConvexUnfolding.Polyhedron.RawCircuitTrace
public import ConvexUnfolding.Polyhedron.StellarHistoryJet

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Integer certificates for the exact stellar seed first-jet invariant. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.RawFacetCertificates
open Lean.Grind
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)
open ConvexUnfolding.SectionB.StellarBirthJet
open ConvexUnfolding.SectionC.StellarNormalJet
open ConvexUnfolding.SectionC.StellarHistoryJet
open ConvexUnfolding.SectionC.RawCircuitTrace

instance (j : RawJet) : Decidable j.Valid := by unfold RawJet.Valid Fraction.Valid; infer_instance

def zero : Fraction := ⟨0,1⟩
def one : Fraction := ⟨1,1⟩
def half : Fraction := ⟨1,2⟩
theorem zero_value : zero.value=0 := Rat.zero_divInt 1
theorem one_value : one.value=1 := by decide +kernel
theorem half_value : half.value=1/2 := by decide +kernel

structure RawJ3 where
  x : RawJet
  y : RawJet
  z : RawJet
  deriving Repr

def RawJ3.value (p : RawJ3) : J3 := ⟨p.x.value,p.y.value,p.z.value⟩
def RawJ3.Valid (p : RawJ3) : Prop := p.x.Valid ∧ p.y.Valid ∧ p.z.Valid
instance (p : RawJ3) : Decidable p.Valid := by unfold RawJ3.Valid; infer_instance

def RawJ3.sub (p q : RawJ3) : RawJ3 :=
  ⟨p.x.add q.x.neg,p.y.add q.y.neg,p.z.add q.z.neg⟩

theorem sub_valid (p q : RawJ3) (hp : p.Valid) (hq : q.Valid) : (p.sub q).Valid :=
  ⟨jet_add_valid _ _ hp.1 (jet_neg_valid _ hq.1),
   jet_add_valid _ _ hp.2.1 (jet_neg_valid _ hq.2.1),
   jet_add_valid _ _ hp.2.2 (jet_neg_valid _ hq.2.2)⟩

theorem sub_value (p q : RawJ3) (hp : p.Valid) (hq : q.Valid) :
    (p.sub q).value=difference p.value q.value := by
  unfold RawJ3.sub RawJ3.value difference
  rw [jet_add_value _ _ hp.1 (jet_neg_valid _ hq.1),
    jet_add_value _ _ hp.2.1 (jet_neg_valid _ hq.2.1),
    jet_add_value _ _ hp.2.2 (jet_neg_valid _ hq.2.2),jet_neg_value,jet_neg_value,jet_neg_value]

def rawIncidence (e n : RawJ3) : RawJet :=
  ((e.x.mul n.x).add (e.y.mul n.y)).add (e.z.mul n.z)

theorem incidence_valid (e n : RawJ3) (he : e.Valid) (hn : n.Valid) : (rawIncidence e n).Valid :=
  jet_add_valid _ _ (jet_add_valid _ _ (jet_mul_valid _ _ he.1 hn.1)
    (jet_mul_valid _ _ he.2.1 hn.2.1)) (jet_mul_valid _ _ he.2.2 hn.2.2)

theorem incidence_value (e n : RawJ3) (he : e.Valid) (hn : n.Valid) :
    (rawIncidence e n).value=incidence e.value n.value := by
  unfold rawIncidence incidence RawJ3.value
  rw [jet_add_value _ _ (jet_add_valid _ _ (jet_mul_valid _ _ he.1 hn.1)
      (jet_mul_valid _ _ he.2.1 hn.2.1)) (jet_mul_valid _ _ he.2.2 hn.2.2),
    jet_add_value _ _ (jet_mul_valid _ _ he.1 hn.1) (jet_mul_valid _ _ he.2.1 hn.2.1),
    jet_mul_value _ _ he.1 hn.1,jet_mul_value _ _ he.2.1 hn.2.1,jet_mul_value _ _ he.2.2 hn.2.2]

def rawArea (e f : RawJ3) : RawJet := (e.x.mul f.y).add (e.y.mul f.x).neg

theorem area_valid (e f : RawJ3) (he : e.Valid) (hf : f.Valid) : (rawArea e f).Valid :=
  jet_add_valid _ _ (jet_mul_valid _ _ he.1 hf.2.1) (jet_neg_valid _ (jet_mul_valid _ _ he.2.1 hf.1))

theorem area_value (e f : RawJ3) (he : e.Valid) (hf : f.Valid) :
    (rawArea e f).value=projectedArea e.value f.value := by
  unfold rawArea projectedArea RawJ3.value
  rw [jet_add_value _ _ (jet_mul_valid _ _ he.1 hf.2.1)
      (jet_neg_valid _ (jet_mul_valid _ _ he.2.1 hf.1)),jet_neg_value,
    jet_mul_value _ _ he.1 hf.2.1,jet_mul_value _ _ he.2.1 hf.1]

def rawGradient (n : RawJ3) : Fraction := (n.x.base.mul n.x.base).add (n.y.base.mul n.y.base)
def rawCoefficient (n : RawJ3) : Fraction := (rawGradient n).neg.mul half

theorem gradient_value (n : RawJ3) (hn : n.Valid) : (rawGradient n).value=gradientSquare n.value := by
  unfold rawGradient
  rw [add_value _ _ (mul_valid _ _ hn.1.1 hn.1.1) (mul_valid _ _ hn.2.1.1 hn.2.1.1),mul_value,mul_value]
  rfl

theorem coefficient_value (n : RawJ3) (hn : n.Valid) :
    (rawCoefficient n).value= -gradientSquare n.value/2 := by
  unfold rawCoefficient
  rw [mul_value,neg_value,gradient_value n hn,half_value]
  grind

def checkStationary (p : RawJ3) : Bool :=
  decide (checkFraction p.x.deriv zero=true ∧ checkFraction p.y.deriv zero=true ∧
    checkFraction p.z.deriv zero=true)

theorem stationary_sound (p : RawJ3) (h : checkStationary p=true) : Stationary p.value := by
  have h := _root_.of_decide_eq_true h
  have hx := (checkFraction_sound p.x.deriv zero h.1).2.2
  have hy := (checkFraction_sound p.y.deriv zero h.2.1).2.2
  have hz := (checkFraction_sound p.z.deriv zero h.2.2).2.2
  rw [zero_value] at hx hy hz
  exact ⟨hx,hy,hz⟩

def checkNormal (n : RawJ3) : Bool :=
  decide (checkFraction (n.z.base.mul n.z.base) one=true ∧
    checkFraction n.x.deriv ((rawCoefficient n).mul n.x.base)=true ∧
    checkFraction n.y.deriv ((rawCoefficient n).mul n.y.base)=true ∧
    checkFraction n.z.deriv ((rawCoefficient n).mul n.z.base)=true)

theorem normal_sound (n : RawJ3) (hn : n.Valid) (h : checkNormal n=true) : NormalForm n.value := by
  have h := _root_.of_decide_eq_true h
  have hc := (checkFraction_sound _ _ h.1).2.2
  have hx := (checkFraction_sound _ _ h.2.1).2.2
  have hy := (checkFraction_sound _ _ h.2.2.1).2.2
  have hz := (checkFraction_sound _ _ h.2.2.2).2.2
  rw [mul_value,one_value] at hc
  rw [mul_value,coefficient_value n hn] at hx hy hz
  exact ⟨hc,hx,hy,hz⟩

structure RawFacet where
  p0 : RawJ3
  p1 : RawJ3
  p2 : RawJ3
  normal : RawJ3
  deriving Repr

def RawFacet.value (f : RawFacet) : Facet := ⟨f.p0.value,f.p1.value,f.p2.value,f.normal.value⟩
def RawFacet.Valid (f : RawFacet) : Prop := f.p0.Valid ∧ f.p1.Valid ∧ f.p2.Valid ∧ f.normal.Valid
instance (f : RawFacet) : Decidable f.Valid := by unfold RawFacet.Valid; infer_instance

def rawDet (f : RawFacet) : Fraction := (rawArea (f.p1.sub f.p0) (f.p2.sub f.p0)).base

def checkFacet (f : RawFacet) : Bool :=
  decide (f.Valid ∧ checkStationary f.p0=true ∧ checkStationary f.p1=true ∧ checkStationary f.p2=true ∧
    checkNormal f.normal=true ∧ (rawDet f).num≠0 ∧
    checkFraction (rawIncidence (f.p1.sub f.p0) f.normal).base zero=true ∧
    checkFraction (rawIncidence (f.p2.sub f.p0) f.normal).base zero=true)

/-- A finite integer certificate proves precisely the existing Good invariant. -/
theorem facet_sound (f : RawFacet) (h : checkFacet f=true) : Good f.value := by
  have h := _root_.of_decide_eq_true h
  have hf := h.1
  have he := sub_valid f.p1 f.p0 hf.2.1 hf.1
  have hg := sub_valid f.p2 f.p0 hf.2.2.1 hf.1
  have hd : (rawDet f).Valid := (area_valid _ _ he hg).1
  have hdn := value_nonzero (rawDet f) hd h.2.2.2.2.2.1
  have hdet : (rawDet f).value=f.value.det := by
    have ha := area_value (f.p1.sub f.p0) (f.p2.sub f.p0) he hg
    rw [sub_value _ _ hf.2.1 hf.1,sub_value _ _ hf.2.2.1 hf.1] at ha
    exact congrArg Jet.value ha
  have hi := (checkFraction_sound _ _ h.2.2.2.2.2.2.1).2.2
  have hj := (checkFraction_sound _ _ h.2.2.2.2.2.2.2).2.2
  rw [zero_value] at hi hj
  have hie := incidence_value (f.p1.sub f.p0) f.normal he hf.2.2.2
  have hje := incidence_value (f.p2.sub f.p0) f.normal hg hf.2.2.2
  rw [sub_value _ _ hf.2.1 hf.1] at hie
  rw [sub_value _ _ hf.2.2.1 hf.1] at hje
  refine ⟨stationary_sound f.p0 h.2.1,stationary_sound f.p1 h.2.2.1,
    stationary_sound f.p2 h.2.2.2.1,normal_sound f.normal hf.2.2.2 h.2.2.2.2.1,?_,?_,?_⟩
  · rw [← hdet]; exact hdn
  · exact (congrArg Jet.value hie).symm.trans hi
  · exact (congrArg Jet.value hje).symm.trans hj

end ConvexUnfolding.SectionC.RawFacetCertificates
