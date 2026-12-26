module

public import ConvexUnfolding.Polyhedron.StellarFirstJet

/-!
# A complete local stellar birth at the level of exact rational first jets

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Parent normal/area jet factors are derived from unit-normal and plane-incidence
identities, rather than assumed as a completed constructor-correctness field.
The output apex uses the actual three inverse-slope barycentrics. Its reference
value and zero first coefficient are proved for arbitrary independent relief.
Real derivatives, interval domains and the global stellar-history induction
remain distinct obligations.
-/

@[expose] public section

namespace ConvexUnfolding.SectionB.StellarBirthJet

open Lean.Grind RationalCircuitIdentities StellarFirstJet

structure J3 where
  x : Jet
  y : Jet
  z : Jet
  deriving Repr

def Stationary (p : J3) : Prop := p.x.slope=0 ∧ p.y.slope=0 ∧ p.z.slope=0

def difference (p q : J3) : J3 :=
  ⟨p.x.add q.x.neg,p.y.add q.y.neg,p.z.add q.z.neg⟩

def incidence (edge normal : J3) : Jet :=
  ((edge.x.mul normal.x).add (edge.y.mul normal.y)).add (edge.z.mul normal.z)

def unitEquation (normal : J3) : Jet :=
  (Jet.parameter.mul ((normal.x.mul normal.x).add (normal.y.mul normal.y))).add
    (normal.z.mul normal.z)

def projectedArea (e f : J3) : Jet := (e.x.mul f.y).add (e.y.mul f.x).neg

def physicalArea (e f normal : J3) : Jet := (projectedArea e f).div normal.z

def gradientSquare (normal : J3) : Rat :=
  normal.x.value*normal.x.value+normal.y.value*normal.y.value

theorem difference_stationary (p q : J3) (hp : Stationary p) (hq : Stationary q) :
    Stationary (difference p q) := by
  rcases hp with ⟨hpx,hpy,hpz⟩
  rcases hq with ⟨hqx,hqy,hqz⟩
  simp [Stationary,difference,Jet.add,Jet.neg,hpx,hpy,hpz,hqx,hqy,hqz] <;> grind

theorem projectedArea_stationary (e f : J3) (he : Stationary e) (hf : Stationary f) :
    (projectedArea e f).slope=0 := by
  rcases he with ⟨hex,hey,hez⟩
  rcases hf with ⟨hfx,hfy,hfz⟩
  simp [projectedArea,Jet.add,Jet.neg,Jet.mul,hex,hey,hfx,hfy] <;> grind

/-- First coefficients of an actual plane normal follow from two independent
stationary parent edges and the scaled unit-normal identity. -/
theorem parent_normal_factors (e f normal : J3)
    (he : Stationary e) (hf : Stationary f)
    (hdet : (projectedArea e f).value ≠ 0)
    (hei : (incidence e normal).value=0) (hed : (incidence e normal).slope=0)
    (hfi : (incidence f normal).value=0) (hfd : (incidence f normal).slope=0)
    (hu : (unitEquation normal).value=1) (hud : (unitEquation normal).slope=0) :
    normal.z.value*normal.z.value=1 ∧
    normal.x.slope=(-gradientSquare normal/2)*normal.x.value ∧
    normal.y.slope=(-gradientSquare normal/2)*normal.y.value ∧
    normal.z.slope=(-gradientSquare normal/2)*normal.z.value := by
  rcases he with ⟨hex,hey,hez⟩
  rcases hf with ⟨hfx,hfy,hfz⟩
  have hc : normal.z.value*normal.z.value=1 := by
    simp only [unitEquation,Jet.add,Jet.mul,Jet.parameter] at hu
    grind
  have hunit : normal.x.value*normal.x.value+normal.y.value*normal.y.value+
      2*normal.z.value*normal.z.slope=0 := by
    simp only [unitEquation,Jet.add,Jet.mul,Jet.parameter] at hud
    grind
  have he0 : e.x.value*normal.x.value+e.y.value*normal.y.value+
      e.z.value*normal.z.value=0 := hei
  have hf0 : f.x.value*normal.x.value+f.y.value*normal.y.value+
      f.z.value*normal.z.value=0 := hfi
  have he1 : e.x.value*normal.x.slope+e.y.value*normal.y.slope+
      e.z.value*normal.z.slope=0 := by
    simp only [incidence,Jet.add,Jet.mul] at hed
    rw [hex,hey,hez] at hed
    grind
  have hf1 : f.x.value*normal.x.slope+f.y.value*normal.y.slope+
      f.z.value*normal.z.slope=0 := by
    simp only [incidence,Jet.add,Jet.mul] at hfd
    rw [hfx,hfy,hfz] at hfd
    grind
  have hdet' : e.x.value*f.y.value-e.y.value*f.x.value≠0 := by
    intro h
    apply hdet
    unfold projectedArea Jet.add Jet.mul Jet.neg
    grind
  have hxa : (e.x.value*f.y.value-e.y.value*f.x.value)*
      (normal.x.slope*normal.z.value-normal.x.value*normal.z.slope)=0 := by
    grind
  have hya : (e.x.value*f.y.value-e.y.value*f.x.value)*
      (normal.y.slope*normal.z.value-normal.y.value*normal.z.slope)=0 := by
    grind
  have hx : normal.x.slope*normal.z.value-normal.x.value*normal.z.slope=0 := by
    rcases Field.of_mul_eq_zero hxa with h | h
    · exact False.elim (hdet' h)
    · exact h
  have hy : normal.y.slope*normal.z.value-normal.y.value*normal.z.slope=0 := by
    rcases Field.of_mul_eq_zero hya with h | h
    · exact False.elim (hdet' h)
    · exact h
  have hz : normal.z.slope=(-gradientSquare normal/2)*normal.z.value := by
    unfold gradientSquare
    grind
  refine ⟨hc,?_,?_,hz⟩ <;> unfold gradientSquare at * <;> grind

/-- The normal-area factor is derived from the literal projected-area quotient. -/
theorem parent_area_factor (e f normal : J3) (G2 : Rat)
    (he : Stationary e) (hf : Stationary f)
    (hc0 : normal.z.value≠0)
    (hcd : normal.z.slope=(-G2/2)*normal.z.value) :
    (physicalArea e f normal).slope=(G2/2)*(physicalArea e f normal).value := by
  have hD := projectedArea_stationary e f he hf
  unfold physicalArea Jet.div Jet.mul Jet.inv
  rw [hD,hcd]
  simp only [Rat.zero_mul,Rat.zero_add,Rat.div_def,Rat.inv_mul_rev]
  grind

def inverseSum (s0 s1 s2 : Jet) : Jet := (s0.inv.add s1.inv).add s2.inv

def weight (s S : Jet) : Jet := s.inv.div S

def weightedCoordinate (l0 l1 l2 p0 p1 p2 : Jet) : Jet :=
  ((l0.mul p0).add (l1.mul p1)).add (l2.mul p2)

/-- Actual three-plane intersection formula from `stellar_step`. -/
def apex (p0 p1 p2 : J3) (s0 s1 s2 : Jet) (R : Rat) : J3 :=
  let S := inverseSum s0 s1 s2
  let l0 := weight s0 S
  let l1 := weight s1 S
  let l2 := weight s2 S
  ⟨weightedCoordinate l0 l1 l2 p0.x p1.x p2.x,
    weightedCoordinate l0 l1 l2 p0.y p1.y p2.y,
    (weightedCoordinate l0 l1 l2 p0.z p1.z p2.z).add ((Jet.constant R).div S)⟩

/-- All three computed inverse-slope weights have their exact reference values. -/
theorem weight_references (s0 s1 s2 : Jet) (b0 b1 b2 : Rat)
    (h0 : s0.value=1/b0) (h1 : s1.value=1/b1) (h2 : s2.value=1/b2)
    (hb : b0+b1+b2=1) :
    (inverseSum s0 s1 s2).value=1 ∧
    (weight s0 (inverseSum s0 s1 s2)).value=b0 ∧
    (weight s1 (inverseSum s0 s1 s2)).value=b1 ∧
    (weight s2 (inverseSum s0 s1 s2)).value=b2 := by
  unfold inverseSum weight Jet.add Jet.div Jet.mul Jet.inv
  rw [h0,h1,h2]
  grind

/-- Reference-exact apex and vanishing first coefficients for every relief. -/
theorem apex_reference_and_zero (p0 p1 p2 : J3) (s0 s1 s2 : Jet)
    (b0 b1 b2 R : Rat)
    (hp0 : Stationary p0) (hp1 : Stationary p1) (hp2 : Stationary p2)
    (h0v : s0.value=1/b0) (h1v : s1.value=1/b1) (h2v : s2.value=1/b2)
    (h0d : s0.slope=0) (h1d : s1.slope=0) (h2d : s2.slope=0)
    (hb : b0+b1+b2=1) :
    let p := apex p0 p1 p2 s0 s1 s2 R
    p.x.value=b0*p0.x.value+b1*p1.x.value+b2*p2.x.value ∧
    p.y.value=b0*p0.y.value+b1*p1.y.value+b2*p2.y.value ∧
    p.z.value=b0*p0.z.value+b1*p1.z.value+b2*p2.z.value+R ∧
    Stationary p := by
  dsimp only
  obtain ⟨hS,hl0,hl1,hl2⟩ := weight_references s0 s1 s2 b0 b1 b2 h0v h1v h2v hb
  have hw := plane_solve_zero_jet s0 s1 s2 (Jet.constant R) h0d h1d h2d rfl
  change (weight s0 (inverseSum s0 s1 s2)).slope=0 ∧
    (weight s1 (inverseSum s0 s1 s2)).slope=0 ∧
    (weight s2 (inverseSum s0 s1 s2)).slope=0 ∧
    ((Jet.constant R).div (inverseSum s0 s1 s2)).slope=0 at hw
  rcases hp0 with ⟨h0x,h0y,h0z⟩
  rcases hp1 with ⟨h1x,h1y,h1z⟩
  rcases hp2 with ⟨h2x,h2y,h2z⟩
  rcases hw with ⟨hl0d,hl1d,hl2d,hRd⟩
  have hRv : ((Jet.constant R).div (inverseSum s0 s1 s2)).value=R := by
    unfold Jet.div Jet.mul Jet.inv Jet.constant
    rw [hS]
    grind
  unfold apex Stationary weightedCoordinate
  simp only [Jet.add,Jet.mul]
  rw [hl0,hl1,hl2,hl0d,hl1d,hl2d,h0x,h0y,h0z,h1x,h1y,h1z,h2x,h2y,h2z,hRv,hRd]
  grind

/-- Actual edge coefficient K in the scaled normal-circle formula. -/
def edgeK (edge normal : J3) : Jet :=
  (edge.y.mul normal.x).add (edge.x.mul normal.y).neg

/-- Actual physical squared edge length as a jet in u=s^2. -/
def edgeQ (edge : J3) : Jet :=
  ((edge.x.mul edge.x).add (edge.y.mul edge.y)).add
    (Jet.parameter.mul (edge.z.mul edge.z))

/-- Actual coordinate-producing portion of one independent-relief stellar birth. -/
def birthApex (p0 p1 p2 normal : J3) (b0 b1 b2 R : Rat) : J3 :=
  let A := physicalArea (difference p1 p0) (difference p2 p0) normal
  let e0 := difference p2 p1
  let e1 := difference p0 p2
  let e2 := difference p1 p0
  let s0 := (side b0 R A normal.z (edgeK e0 normal) (edgeQ e0)).slope
  let s1 := (side b1 R A normal.z (edgeK e1 normal) (edgeQ e1)).slope
  let s2 := (side b2 R A normal.z (edgeK e2 normal) (edgeQ e2)).slope
  apex p0 p1 p2 s0 s1 s2 R

/-- Full reference-value and zero-first-coefficient theorem for the actual
local stellar apex circuit. Parent scalar jet factors are derived inside the
proof from incidence and the unit-normal identity. -/
theorem birth_reference_and_zero (p0 p1 p2 normal : J3) (b0 b1 b2 R : Rat)
    (hp0 : Stationary p0) (hp1 : Stationary p1) (hp2 : Stationary p2)
    (hdet : (projectedArea (difference p1 p0) (difference p2 p0)).value≠0)
    (hei : (incidence (difference p1 p0) normal).value=0)
    (hed : (incidence (difference p1 p0) normal).slope=0)
    (hfi : (incidence (difference p2 p0) normal).value=0)
    (hfd : (incidence (difference p2 p0) normal).slope=0)
    (hu : (unitEquation normal).value=1) (hud : (unitEquation normal).slope=0)
    (hb0 : b0≠0) (hb1 : b1≠0) (hb2 : b2≠0) (hb : b0+b1+b2=1) :
    let p := birthApex p0 p1 p2 normal b0 b1 b2 R
    p.x.value=b0*p0.x.value+b1*p1.x.value+b2*p2.x.value ∧
    p.y.value=b0*p0.y.value+b1*p1.y.value+b2*p2.y.value ∧
    p.z.value=b0*p0.z.value+b1*p1.z.value+b2*p2.z.value+R ∧
    Stationary p := by
  let e := difference p1 p0
  let f := difference p2 p0
  let A := physicalArea e f normal
  have he : Stationary e := difference_stationary p1 p0 hp1 hp0
  have hf : Stationary f := difference_stationary p2 p0 hp2 hp0
  obtain ⟨hc,hax,hay,hcd⟩ := parent_normal_factors e f normal he hf hdet hei hed hfi hfd hu hud
  have hc0 : normal.z.value≠0 := by grind
  have hA : A.value≠0 := by
    intro h
    apply hdet
    change (physicalArea e f normal).value=0 at h
    unfold physicalArea Jet.div Jet.mul Jet.inv at h
    grind
  have hAd : A.slope=(gradientSquare normal/2)*A.value :=
    parent_area_factor e f normal (gradientSquare normal) he hf hc0 hcd
  have h0 := slope_reference_and_zero b0 R (gradientSquare normal) A normal.z
    (edgeK (difference p2 p1) normal) (edgeQ (difference p2 p1)) hb0 hA hc hAd hcd
  have h1 := slope_reference_and_zero b1 R (gradientSquare normal) A normal.z
    (edgeK (difference p0 p2) normal) (edgeQ (difference p0 p2)) hb1 hA hc hAd hcd
  have h2 := slope_reference_and_zero b2 R (gradientSquare normal) A normal.z
    (edgeK (difference p1 p0) normal) (edgeQ (difference p1 p0)) hb2 hA hc hAd hcd
  exact apex_reference_and_zero p0 p1 p2 _ _ _ b0 b1 b2 R hp0 hp1 hp2
    h0.1 h1.1 h2.1 h0.2 h1.2 h2.2 hb

end ConvexUnfolding.SectionB.StellarBirthJet
