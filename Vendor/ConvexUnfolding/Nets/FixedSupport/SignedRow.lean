module

public import ConvexUnfolding.Nets.FixedSupport.ReferenceHistory
public import ConvexUnfolding.Polyhedron.Source.SourceFanReferenceSupport
public import ConvexUnfolding.Input.BinaryHullSupport

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Support rows of actual fixed facets from reference corners

For an oriented literal facet `f` (the invariant the inherited history
preserves), the inherited support functional
`SourceFanReferenceSupport.signedSide (f.value 0) p` has the sign of
`-rowValue (refFacet f) p`, where
`rowValue F p = -det3(F.p1 - F.p0, F.p2 - F.p0, p - F.p0)` is the support row of
the addendum (`λ_a h_a + λ_b h_b + λ_c h_c - area h_p`). The normal is not
needed: the two incidence equations, `n_z^2 = 1` and the positive area
`det/n_z > 0` give `signedSide · (det · n_z) = det3` with `det · n_z > 0`.

Proved: `value_zero_jet` (evaluation at `0` is the first-jet value),
`value_corners`, `signed_row_identity`, `signed_row_neg` and `signed_row_eq`.
Nothing here is specific to the fixed construction.
-/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.DividedDifference
open ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.StellarOrientation
open ConvexUnfolding.SectionD.SourceFanReferenceSupport
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open ConvexUnfolding.SectionB.StellarBirthJet (incidence difference projectedArea)

/-- The support row of a reference facet at a point (addendum convention). -/
def rowValue (F : RFacet Rat) (px py pz : Rat) : Rat :=
  let ux := F.p1.x-F.p0.x
  let uy := F.p1.y-F.p0.y
  let uz := F.p1.z-F.p0.z
  let vx := F.p2.x-F.p0.x
  let vy := F.p2.y-F.p0.y
  let vz := F.p2.z-F.p0.z
  Neg.neg ((px-F.p0.x)*(uy*vz-uz*vy)+(py-F.p0.y)*(uz*vx-ux*vz)+(pz-F.p0.z)*(ux*vy-uy*vx))

/-- Evaluation at the reference parameter is the first-jet value. -/
theorem value_zero_jet (e : Expr) : PointwiseEvaluation.value 0 e=(totalJet e).value := by
  induction e with
  | const q => rfl
  | param => rfl
  | neg e ih =>
    show -(PointwiseEvaluation.value 0 e)=-(totalJet e).value
    rw [ih]
  | add e f ihe ihf =>
    show PointwiseEvaluation.value 0 e+PointwiseEvaluation.value 0 f=
      (totalJet e).value+(totalJet f).value
    rw [ihe,ihf]
  | mul e f ihe ihf =>
    show PointwiseEvaluation.value 0 e*PointwiseEvaluation.value 0 f=
      (totalJet e).value*(totalJet f).value
    rw [ihe,ihf]
  | inv e ih =>
    show 1/PointwiseEvaluation.value 0 e=1/(totalJet e).value
    rw [ih]

theorem value_point (p : E3) : p.value 0=⟨(refPt p).x,(refPt p).y,(refPt p).z⟩ := by
  unfold E3.value refPt
  rw [value_zero_jet,value_zero_jet,value_zero_jet]

theorem value_corners (f : EFacet) :
    (f.value 0).p0=⟨(refFacet f).p0.x,(refFacet f).p0.y,(refFacet f).p0.z⟩ ∧
    (f.value 0).p1=⟨(refFacet f).p1.x,(refFacet f).p1.y,(refFacet f).p1.z⟩ ∧
    (f.value 0).p2=⟨(refFacet f).p2.x,(refFacet f).p2.y,(refFacet f).p2.z⟩ :=
  ⟨value_point f.p0,value_point f.p1,value_point f.p2⟩

/-- Pure algebra: two incidences turn the dot product into the 3x3 determinant. -/
theorem dot_det3 (ux uy uz vx vy vz nx ny nz wx wy wz : Rat)
    (i1 : ux*nx+uy*ny+uz*nz=0) (i2 : vx*nx+vy*ny+vz*nz=0) :
    (ux*vy-uy*vx)*(wx*nx+wy*ny+wz*nz)=
      nz*(wx*(uy*vz-uz*vy)+wy*(uz*vx-ux*vz)+wz*(ux*vy-uy*vx)) := by
  have key : (ux*vy-uy*vx)*(wx*nx+wy*ny+wz*nz)=
      nz*(wx*(uy*vz-uz*vy)+wy*(uz*vx-ux*vz)+wz*(ux*vy-uy*vx))+
      wx*(vy*(ux*nx+uy*ny+uz*nz)-uy*(vx*nx+vy*ny+vz*nz))+
      wy*(ux*(vx*nx+vy*ny+vz*nz)-vx*(ux*nx+uy*ny+uz*nz)) := by grind
  rw [key,i1,i2]
  grind

/-- `signedSide · (det · n_z) = -rowValue` for an oriented literal facet. -/
theorem signed_row_identity (f : EFacet) (hf : Oriented f) (p : Q3) :
    signedSide (f.value 0) p*((StellarHistoryJet.Facet.det f.jet)*(totalJet f.normal.z).value)=
      -rowValue (refFacet f) p.x p.y p.z ∧
    0<(StellarHistoryJet.Facet.det f.jet)*(totalJet f.normal.z).value := by
  obtain ⟨⟨_,⟨_,_,_,hn,_,hi,hj⟩⟩,harea⟩ := hf
  have hnz : (totalJet f.normal.z).value*(totalJet f.normal.z).value=1 := hn.1
  rw [area_jet,StellarHistoryJet.area_value] at harea
  have hdn : StellarHistoryJet.Facet.det f.jet*(totalJet f.normal.z).value=
      StellarHistoryJet.Facet.det f.jet/(totalJet f.normal.z).value := by
    have hne : (totalJet f.normal.z).value≠0 := by
      intro h; rw [h] at hnz; grind
    grind
  refine ⟨?_,by rw [hdn]; exact harea⟩
  have hv := value_corners f
  have hnv : (f.value 0).normal=⟨(totalJet f.normal.x).value,(totalJet f.normal.y).value,
      (totalJet f.normal.z).value⟩ := value_point f.normal
  unfold signedSide
  rw [hv.1,hnv]
  unfold incidence difference Jet.add Jet.mul Jet.neg at hi hj
  unfold StellarHistoryJet.Facet.det projectedArea difference Jet.add Jet.mul Jet.neg
  unfold rowValue refFacet refPt
  simp only [dot3,sub3] at *
  simp only [EFacet.jet,E3.jet] at *
  have h := dot_det3 _ _ _ _ _ _ _ _ _ (p.x-(totalJet f.p0.x).value) (p.y-(totalJet f.p0.y).value)
    (p.z-(totalJet f.p0.z).value) hi hj
  generalize (totalJet f.normal.z).value = nz at *
  generalize (p.x - (totalJet f.p0.x).value) * (totalJet f.normal.x).value +
      (p.y - (totalJet f.p0.y).value) * (totalJet f.normal.y).value +
      (p.z - (totalJet f.p0.z).value) * nz = s at *
  have h3 : nz*(_)=nz*(_) := congrArg (fun q => nz*q) h
  grind

/-- Strict inner side: `signedSide < 0` iff the support row is positive. -/
theorem signed_row_neg (f : EFacet) (hf : Oriented f) (p : Q3) :
    signedSide (f.value 0) p<0 ↔ 0<rowValue (refFacet f) p.x p.y p.z := by
  obtain ⟨he,hpos⟩ := signed_row_identity f hf p
  generalize StellarHistoryJet.Facet.det f.jet*(totalJet f.normal.z).value = c at he hpos
  generalize signedSide (f.value 0) p = s at he
  generalize rowValue (refFacet f) p.x p.y p.z = r at he
  constructor
  · intro hs
    have : s*c<0 := by
      have := Rat.mul_lt_mul_of_pos_right hs hpos
      grind
    grind
  · intro hr
    by_cases hs : s<0
    · exact hs
    · have h0 : 0≤s := by grind
      have := Rat.mul_nonneg h0 (Rat.le_of_lt hpos)
      grind

/-- Weak inner side and equality follow the row as well. -/
theorem signed_row_eq (f : EFacet) (hf : Oriented f) (p : Q3) :
    signedSide (f.value 0) p=0 ↔ rowValue (refFacet f) p.x p.y p.z=0 := by
  obtain ⟨he,hpos⟩ := signed_row_identity f hf p
  generalize StellarHistoryJet.Facet.det f.jet*(totalJet f.normal.z).value = c at he hpos
  generalize signedSide (f.value 0) p = s at he
  generalize rowValue (refFacet f) p.x p.y p.z = r at he
  constructor
  · intro hs; rw [hs] at he; grind
  · intro hr
    rw [hr] at he
    have hc : c≠0 := Rat.ne_of_gt hpos
    by_cases hs : s=0
    · exact hs
    · exfalso
      have h0 : s*c=0 := by rw [he]; grind
      have := Rat.mul_eq_zero.mp h0
      grind

end ConvexUnfolding.SectionH.FixedSupport
