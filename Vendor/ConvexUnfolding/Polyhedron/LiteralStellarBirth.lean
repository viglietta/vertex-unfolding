module

public import ConvexUnfolding.Polyhedron.LiteralStellarScalar

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Literal three-side arithmetic, inverse-slope weights and the stellar apex. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.LiteralStellarBirth
open Lean.Grind
open ConvexUnfolding.SectionB
open ConvexUnfolding.SectionC.DividedDifference
open ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.LiteralStellarScalar
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open ConvexUnfolding.SectionB.StellarFirstJet
open ConvexUnfolding.SectionB.StellarBirthJet
open ConvexUnfolding.SectionC.StellarNormalJet
open ConvexUnfolding.SectionC.StellarHistoryJet (Birth)

structure EFacet where
  p0 : E3
  p1 : E3
  p2 : E3
  normal : E3
  deriving Repr

def EFacet.jet (f : EFacet) : StellarHistoryJet.Facet := ⟨f.p0.jet,f.p1.jet,f.p2.jet,f.normal.jet⟩
def EFacet.Safe (f : EFacet) : Prop := f.p0.Safe ∧ f.p1.Safe ∧ f.p2.Safe ∧ f.normal.Safe
def EFacet.Good (f : EFacet) : Prop := f.Safe ∧ StellarHistoryJet.Good f.jet

def area (f : EFacet) : Expr :=
  let e := f.p1.sub f.p0
  let g := f.p2.sub f.p0
  (e.x*g.y-e.y*g.x)/f.normal.z

def side0 (f : EFacet) (b : Birth) : ESide := scalar b.b0 b.relief (area f) f.normal (f.p2.sub f.p1)
def side1 (f : EFacet) (b : Birth) : ESide := scalar b.b1 b.relief (area f) f.normal (f.p0.sub f.p2)
def side2 (f : EFacet) (b : Birth) : ESide := scalar b.b2 b.relief (area f) f.normal (f.p1.sub f.p0)

def inverseSlope (s : Expr) : Expr := 1/s

def inverseSum (s0 s1 s2 : Expr) : Expr :=
  ((0+inverseSlope s0)+inverseSlope s1)+inverseSlope s2

def weight (s S : Expr) : Expr := inverseSlope s/S

def coordinate (l0 l1 l2 p0 p1 p2 : Expr) : Expr := ((0+l0*p0)+l1*p1)+l2*p2

/-- Literal sum and trailing zero operations follow Python's exact ordering. -/
def apex (p0 p1 p2 : E3) (s0 s1 s2 : Expr) (R : Rat) : E3 :=
  let S := inverseSum s0 s1 s2
  let l0 := weight s0 S
  let l1 := weight s1 S
  let l2 := weight s2 S
  ⟨coordinate l0 l1 l2 p0.x p1.x p2.x+0,
   coordinate l0 l1 l2 p0.y p1.y p2.y+0,
   coordinate l0 l1 l2 p0.z p1.z p2.z+Expr.const R/S⟩

def birthPoint (f : EFacet) (b : Birth) : E3 :=
  apex f.p0 f.p1 f.p2 (side0 f b).slope (side1 f b).slope (side2 f b).slope b.relief

theorem area_jet (f : EFacet) : totalJet (area f)=StellarHistoryJet.area f.jet := rfl

theorem inverseSlope_jet (s : Expr) : totalJet (inverseSlope s)=(totalJet s).inv := by
  simp only [inverseSlope,total_div,total_one,Jet.div,jet_one_mul]

theorem inverseSum_jet (s0 s1 s2 : Expr) :
    totalJet (inverseSum s0 s1 s2)=StellarBirthJet.inverseSum (totalJet s0) (totalJet s1) (totalJet s2) := by
  simp only [inverseSum,total_add,total_zero,inverseSlope_jet,jet_zero_add,StellarBirthJet.inverseSum]

theorem weight_jet (s S : Expr) :
    totalJet (weight s S)=StellarBirthJet.weight (totalJet s) (totalJet S) := by
  simp only [weight,total_div,inverseSlope_jet,StellarBirthJet.weight]

theorem coordinate_jet (l0 l1 l2 p0 p1 p2 : Expr) :
    totalJet (coordinate l0 l1 l2 p0 p1 p2)=
      weightedCoordinate (totalJet l0) (totalJet l1) (totalJet l2) (totalJet p0) (totalJet p1) (totalJet p2) := by
  simp only [coordinate,total_add,total_mul,total_zero,jet_zero_add,weightedCoordinate]

theorem apex_jet (p0 p1 p2 : E3) (s0 s1 s2 : Expr) (R : Rat) :
    (apex p0 p1 p2 s0 s1 s2 R).jet=
      StellarBirthJet.apex p0.jet p1.jet p2.jet (totalJet s0) (totalJet s1) (totalJet s2) R := by
  simp only [apex,E3.jet,total_add,total_zero,total_const,total_div,coordinate_jet,
    weight_jet,inverseSum_jet,jet_add_zero,StellarBirthJet.apex]

theorem side0_jets (f : EFacet) (b : Birth) :
    totalJet (side0 f b).slope=
      (side b.b0 b.relief (StellarHistoryJet.area f.jet) f.jet.normal.z
        (StellarBirthJet.edgeK (difference f.jet.p2 f.jet.p1) f.jet.normal)
        (StellarBirthJet.edgeQ (difference f.jet.p2 f.jet.p1))).slope := by
  have h := (scalar_jets b.b0 b.relief (area f) f.normal (f.p2.sub f.p1)).2.2.2.2.2.1
  rw [area_jet,E3.sub_jet] at h
  exact h

theorem side1_jets (f : EFacet) (b : Birth) :
    totalJet (side1 f b).slope=
      (side b.b1 b.relief (StellarHistoryJet.area f.jet) f.jet.normal.z
        (StellarBirthJet.edgeK (difference f.jet.p0 f.jet.p2) f.jet.normal)
        (StellarBirthJet.edgeQ (difference f.jet.p0 f.jet.p2))).slope := by
  have h := (scalar_jets b.b1 b.relief (area f) f.normal (f.p0.sub f.p2)).2.2.2.2.2.1
  rw [area_jet,E3.sub_jet] at h
  exact h

theorem side2_jets (f : EFacet) (b : Birth) :
    totalJet (side2 f b).slope=
      (side b.b2 b.relief (StellarHistoryJet.area f.jet) f.jet.normal.z
        (StellarBirthJet.edgeK (difference f.jet.p1 f.jet.p0) f.jet.normal)
        (StellarBirthJet.edgeQ (difference f.jet.p1 f.jet.p0))).slope := by
  have h := (scalar_jets b.b2 b.relief (area f) f.normal (f.p1.sub f.p0)).2.2.2.2.2.1
  rw [area_jet,E3.sub_jet] at h
  exact h

/-- The literal operation tree is exactly the previously proved actual birth jet. -/
theorem birthPoint_jet (f : EFacet) (b : Birth) :
    (birthPoint f b).jet=StellarHistoryJet.birthPoint f.jet b := by
  unfold birthPoint
  rw [apex_jet,side0_jets,side1_jets,side2_jets]
  rfl

theorem normal0_jet (f : EFacet) (b : Birth) :
    (side0 f b).normal.jet=StellarHistoryJet.sideNormal f.jet b := by
  have h := (scalar_jets b.b0 b.relief (area f) f.normal (f.p2.sub f.p1)).2.2.2.2.2.2
  rw [area_jet,E3.sub_jet] at h
  exact h

theorem normal1_jet (f : EFacet) (b : Birth) :
    (side1 f b).normal.jet=StellarHistoryJet.sideNormal f.jet.cycle b.cycle := by
  have h := (scalar_jets b.b1 b.relief (area f) f.normal (f.p0.sub f.p2)).2.2.2.2.2.2
  rw [area_jet,E3.sub_jet] at h
  unfold StellarHistoryJet.sideNormal
  rw [StellarHistoryJet.area_cycle]
  exact h

theorem normal2_jet (f : EFacet) (b : Birth) :
    (side2 f b).normal.jet=StellarHistoryJet.sideNormal f.jet.cycle.cycle b.cycle.cycle := by
  have h := (scalar_jets b.b2 b.relief (area f) f.normal (f.p1.sub f.p0)).2.2.2.2.2.2
  rw [area_jet,E3.sub_jet] at h
  unfold StellarHistoryJet.sideNormal
  rw [StellarHistoryJet.area_cycle,StellarHistoryJet.area_cycle]
  exact h

theorem area_safe (f : EFacet) (hf : f.Good) : Safe (area f) := by
  have he := E3.sub_safe f.p1 f.p0 hf.1.2.1 hf.1.1
  have hg := E3.sub_safe f.p2 f.p0 hf.1.2.2.1 hf.1.1
  have hc := hf.2.2.2.2.1.1
  have hnz : (totalJet f.normal.z).value≠0 := by
    change f.jet.normal.z.value≠0
    grind
  exact safe_div _ _ (safe_sub _ _ (safe_mul _ _ he.1 hg.2.1) (safe_mul _ _ he.2.1 hg.1))
    hf.1.2.2.2.2.2 hnz

/-- All emitted sides are structurally safe without running a trusted validator. -/
theorem sides_safe (f : EFacet) (b : Birth) (hf : f.Good) (hb : b.Valid) :
    Safe (side0 f b).slope ∧ Safe (side1 f b).slope ∧ Safe (side2 f b).slope ∧
    (side0 f b).normal.Safe ∧ (side1 f b).normal.Safe ∧ (side2 f b).normal.Safe := by
  have hA := area_safe f hf
  have hA0 : (totalJet (area f)).value≠0 := by rw [area_jet]; exact StellarHistoryJet.area_nonzero f.jet hf.2
  have hAd : (totalJet (area f)).slope=(gradientSquare f.normal.jet/2)*(totalJet (area f)).value := by
    rw [area_jet]
    exact StellarHistoryJet.area_factor f.jet hf.2
  have hc := hf.2.2.2.2.1.1
  have hcd := hf.2.2.2.2.1.2.2.2
  have h0 := scalar_safe b.b0 b.relief (area f) f.normal (f.p2.sub f.p1) hA hf.1.2.2.2
    (E3.sub_safe f.p2 f.p1 hf.1.2.2.1 hf.1.2.1) hb.1 hA0 hc hAd hcd
  have h1 := scalar_safe b.b1 b.relief (area f) f.normal (f.p0.sub f.p2) hA hf.1.2.2.2
    (E3.sub_safe f.p0 f.p2 hf.1.1 hf.1.2.2.1) hb.2.1 hA0 hc hAd hcd
  have h2 := scalar_safe b.b2 b.relief (area f) f.normal (f.p1.sub f.p0) hA hf.1.2.2.2
    (E3.sub_safe f.p1 f.p0 hf.1.2.1 hf.1.1) hb.2.2.1 hA0 hc hAd hcd
  exact ⟨h0.2.2.2.2.2.1,h1.2.2.2.2.2.1,h2.2.2.2.2.2.1,
    h0.2.2.2.2.2.2,h1.2.2.2.2.2.2,h2.2.2.2.2.2.2⟩

theorem slope_references (f : EFacet) (b : Birth) (hf : f.Good) (hb : b.Valid) :
    (totalJet (side0 f b).slope).value=1/b.b0 ∧
    (totalJet (side1 f b).slope).value=1/b.b1 ∧
    (totalJet (side2 f b).slope).value=1/b.b2 := by
  have hA0 := StellarHistoryJet.area_nonzero f.jet hf.2
  have hAd := StellarHistoryJet.area_factor f.jet hf.2
  have hc := hf.2.2.2.2.1.1
  have hcd := hf.2.2.2.2.1.2.2.2
  rw [side0_jets,side1_jets,side2_jets]
  exact ⟨(slope_reference_and_zero b.b0 b.relief _ _ _ _ _ hb.1 hA0 hc hAd hcd).1,
    (slope_reference_and_zero b.b1 b.relief _ _ _ _ _ hb.2.1 hA0 hc hAd hcd).1,
    (slope_reference_and_zero b.b2 b.relief _ _ _ _ _ hb.2.2.1 hA0 hc hAd hcd).1⟩

theorem apex_safe (p0 p1 p2 : E3) (s0 s1 s2 : Expr) (R : Rat)
    (hp0 : p0.Safe) (hp1 : p1.Safe) (hp2 : p2.Safe)
    (hs0 : Safe s0) (hs1 : Safe s1) (hs2 : Safe s2)
    (h0 : (totalJet s0).value≠0) (h1 : (totalJet s1).value≠0) (h2 : (totalJet s2).value≠0)
    (hS : (totalJet (inverseSum s0 s1 s2)).value≠0) : (apex p0 p1 p2 s0 s1 s2 R).Safe := by
  have hi0 := safe_div 1 s0 (safe_const 1) hs0 h0
  have hi1 := safe_div 1 s1 (safe_const 1) hs1 h1
  have hi2 := safe_div 1 s2 (safe_const 1) hs2 h2
  have hsum : Safe (inverseSum s0 s1 s2) :=
    safe_add _ _ (safe_add _ _ (safe_add _ _ (safe_const 0) hi0) hi1) hi2
  have hl0 := safe_div _ _ hi0 hsum hS
  have hl1 := safe_div _ _ hi1 hsum hS
  have hl2 := safe_div _ _ hi2 hsum hS
  have hcoord : ∀ x y z, Safe x → Safe y → Safe z →
      Safe (coordinate (weight s0 (inverseSum s0 s1 s2)) (weight s1 (inverseSum s0 s1 s2))
        (weight s2 (inverseSum s0 s1 s2)) x y z) := by
    intro x y z hx hy hz
    exact safe_add _ _ (safe_add _ _ (safe_add _ _ (safe_const 0) (safe_mul _ _ hl0 hx))
      (safe_mul _ _ hl1 hy)) (safe_mul _ _ hl2 hz)
  exact ⟨safe_add _ _ (hcoord _ _ _ hp0.1 hp1.1 hp2.1) (safe_const 0),
    safe_add _ _ (hcoord _ _ _ hp0.2.1 hp1.2.1 hp2.2.1) (safe_const 0),
    safe_add _ _ (hcoord _ _ _ hp0.2.2 hp1.2.2 hp2.2.2) (safe_div _ _ (safe_const R) hsum hS)⟩

/-- The complete literal coordinate-producing circuit has no zero reference inverse. -/
theorem birthPoint_safe (f : EFacet) (b : Birth) (hf : f.Good) (hb : b.Valid) :
    (birthPoint f b).Safe := by
  obtain ⟨hs0,hs1,hs2,hn0,hn1,hn2⟩ := sides_safe f b hf hb
  obtain ⟨h0,h1,h2⟩ := slope_references f b hf hb
  have hz0 : (totalJet (side0 f b).slope).value≠0 := by rw [h0]; have h := hb.1; grind
  have hz1 : (totalJet (side1 f b).slope).value≠0 := by rw [h1]; have h := hb.2.1; grind
  have hz2 : (totalJet (side2 f b).slope).value≠0 := by rw [h2]; have h := hb.2.2.1; grind
  have hS : (totalJet (inverseSum (side0 f b).slope (side1 f b).slope (side2 f b).slope)).value=1 := by
    rw [inverseSum_jet]
    exact (weight_references _ _ _ b.b0 b.b1 b.b2 h0 h1 h2 hb.2.2.2).1
  exact apex_safe f.p0 f.p1 f.p2 _ _ _ b.relief hf.1.1 hf.1.2.1 hf.1.2.2.1 hs0 hs1 hs2
    hz0 hz1 hz2 (by rw [hS]; decide)

end ConvexUnfolding.SectionC.LiteralStellarBirth
