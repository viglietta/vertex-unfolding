module

public import ConvexUnfolding.Polyhedron.Source.SourcePlaneJets
public import ConvexUnfolding.Polyhedron.Source.SourceFanGeometry

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
The literal independent source fan has safe stationary vertices, the exact
normal first-jet invariant and positive reference area. Only scalar reference
slope/order conditions remain; no geometry or certificate field is supplied. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceFanJets
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open ConvexUnfolding.SectionB.StellarBirthJet
open DividedDifference ExprSafety PointwiseEvaluation LiteralStellarBirth
  StellarOrientation LiteralBodyCertificate AnalyticCircuit PointwiseSpatialArea
  SourcePlaneLiteral SourcePlaneJets SourceFanGeometry

/-- Scalar conditions read from the exact reference intersections. The list
contains only rational gradients, with no claimed geometry or proof fields. -/
def ReferenceOrder (y : Rat) (g : Gradient) : List Gradient → Prop
  | [] => 0<y
  | h::hs => g.2≠h.2 ∧ (referencePoint g.1 g.2 h.1 h.2).y<y ∧
      ReferenceOrder (referencePoint g.1 g.2 h.1 h.2).y h hs

theorem e3_defined_zero (p : E3) (hs : p.Safe) : p.DefinedAt 0 :=
  ⟨(safe_iff_defined_zero p.x).mp hs.1,(safe_iff_defined_zero p.y).mp hs.2.1,
    (safe_iff_defined_zero p.z).mp hs.2.2⟩

theorem reference_incidence (p q n : E3) :
    (incidence (difference p.jet q.jet) n.jet).value=
      dot3 (sub3 (p.value 0) (q.value 0)) (n.value 0) := by
  unfold incidence difference E3.jet dot3 sub3 E3.value
  simp only [Jet.add,Jet.mul,Jet.neg,total_jet_reference]
  grind

theorem reference_det (f : EFacet) : f.jet.det=PointwiseStellarAlgebra.det (f.value 0) := by
  unfold EFacet.jet StellarHistoryJet.Facet.det projectedArea difference E3.jet
    PointwiseStellarAlgebra.det EFacet.value E3.value
  simp only [Jet.add,Jet.mul,Jet.neg,total_jet_reference]
  grind

/-- A generic bridge from already derived structural and scalar reference
facts to the exact invariant consumed by the literal body checker. -/
theorem oriented_from_reference (f : EFacet) (hs : f.Safe)
    (h0 : Stationary f.p0.jet) (h1 : Stationary f.p1.jet) (h2 : Stationary f.p2.jet)
    (hn : StellarNormalJet.NormalForm f.normal.jet)
    (hg : PointwiseStellarAlgebra.Good 0 (f.value 0))
    (hd : 0<PointwiseStellarAlgebra.det (f.value 0))
    (hz : value 0 f.normal.z=1) : Oriented f := by
  refine ⟨⟨hs,?_⟩,?_⟩
  · refine ⟨h0,h1,h2,hn,?_,?_,?_⟩
    · rewrite [reference_det]
      grind
    · change (incidence (difference f.p1.jet f.p0.jet) f.normal.jet).value=0
      rewrite [reference_incidence]
      exact hg.2.1
    · change (incidence (difference f.p2.jet f.p0.jet) f.normal.jet).value=0
      rewrite [reference_incidence]
      exact hg.2.2.1
  · rewrite [total_jet_reference,PointwiseEvaluation.area_value]
    change 0<PointwiseStellarAlgebra.det (f.value 0)/value 0 f.normal.z
    rewrite [hz]
    grind

theorem root0_safe : root0.Safe := ⟨safe_const 0,safe_const 0,safe_const 0⟩
theorem root1_safe : root1.Safe := ⟨safe_const 1,safe_const 0,safe_const 0⟩
theorem root0_stationary : Stationary root0.jet := ⟨rfl,rfl,rfl⟩
theorem root1_stationary : Stationary root1.jet := ⟨rfl,rfl,rfl⟩
theorem flatRoot_safe (y : Rat) : (flatRoot y).Safe := ⟨safe_const (1/2),safe_const y,safe_const 0⟩
theorem flatRoot_stationary (y : Rat) : Stationary (flatRoot y).jet := ⟨rfl,rfl,rfl⟩

theorem normal_z_reference (gx gy : Rat) : value 0 (normal gx gy).z=1 :=
  congrArg Q3.z ((normal_value 0 gx gy).trans (normal_reference gx gy))

theorem reflectX_safe (n : E3) (hs : n.Safe) : (reflectX n).Safe :=
  ⟨safe_neg n.x hs.1,hs.2.1,hs.2.2⟩

theorem reflectX_form (n : E3) (hn : StellarNormalJet.NormalForm n.jet) :
    StellarNormalJet.NormalForm (reflectX n).jet := by
  unfold StellarNormalJet.NormalForm gradientSquare E3.jet at *
  simp only [reflectX,total_neg,Jet.neg]
  grind

theorem left_oriented (p q : E3) (g : Gradient)
    (hs : p.Safe) (ht : q.Safe) (hps : Stationary p.jet) (hqs : Stationary q.jet)
    (hpx : (p.value 0).x=1/2) (hqx : (q.value 0).x=1/2)
    (hp : dot3 (p.value 0) (normalValue 0 g.1 g.2)=0)
    (hq : dot3 (q.value 0) (normalValue 0 g.1 g.2)=0)
    (hy : (q.value 0).y<(p.value 0).y) : Oriented (left p q (normal g.1 g.2)) := by
  have hz : (normalValue 0 g.1 g.2).z≠0 := by rewrite [normal_reference]; change (1:Rat)≠0; decide +kernel
  apply oriented_from_reference _ ⟨hs,root0_safe,ht,normal_safe g.1 g.2⟩
    hps root0_stationary hqs (normal_form g.1 g.2)
  · change PointwiseStellarAlgebra.Good 0
      ⟨p.value 0,root0.value 0,q.value 0,(normal g.1 g.2).value 0⟩
    rewrite [root0_value,normal_value]
    exact left_good 0 _ _ _ (by simpa only [Rat.zero_mul] using normal_unit 0 g.1 g.2) hp hq hz
  · change 0<(0-(p.value 0).x)*((q.value 0).y-(p.value 0).y)-
      (0-(p.value 0).y)*((q.value 0).x-(p.value 0).x)
    rewrite [hpx,hqx]
    grind
  · exact normal_z_reference g.1 g.2

theorem right_oriented (p q : E3) (g : Gradient)
    (hs : p.Safe) (ht : q.Safe) (hps : Stationary p.jet) (hqs : Stationary q.jet)
    (hpx : (p.value 0).x=1/2) (hqx : (q.value 0).x=1/2)
    (hp : dot3 (p.value 0) (normalValue 0 g.1 g.2)=0)
    (hq : dot3 (q.value 0) (normalValue 0 g.1 g.2)=0)
    (hy : (q.value 0).y<(p.value 0).y) : Oriented (right p q (normal g.1 g.2)) := by
  have hz : (normalValue 0 g.1 g.2).z≠0 := by rewrite [normal_reference]; change (1:Rat)≠0; decide +kernel
  apply oriented_from_reference _ ⟨root1_safe,hs,ht,reflectX_safe _ (normal_safe g.1 g.2)⟩
    root1_stationary hps hqs (reflectX_form _ (normal_form g.1 g.2))
  · change PointwiseStellarAlgebra.Good 0
      ⟨root1.value 0,p.value 0,q.value 0,(reflectX (normal g.1 g.2)).value 0⟩
    rewrite [root1_value,reflectX_value,normal_value]
    exact right_good 0 _ _ _ (by simpa only [Rat.zero_mul] using normal_unit 0 g.1 g.2) hpx hqx hp hq hz
  · change 0<((p.value 0).x-1)*((q.value 0).y-0)-((p.value 0).y-0)*((q.value 0).x-1)
    rewrite [hpx,hqx]
    grind
  · exact normal_z_reference g.1 g.2

theorem base_oriented (p : E3) (g : Gradient)
    (hs : p.Safe) (hps : Stationary p.jet)
    (hp : dot3 (p.value 0) (normalValue 0 g.1 g.2)=0)
    (hx : g.1=0) (hy : 0<(p.value 0).y) : Oriented (base p (normal g.1 g.2)) := by
  have hz : (normalValue 0 g.1 g.2).z≠0 := by rewrite [normal_reference]; change (1:Rat)≠0; decide +kernel
  have hnx : (normalValue 0 g.1 g.2).x=0 := by rewrite [normal_reference]; exact hx
  apply oriented_from_reference _ ⟨root0_safe,root1_safe,hs,normal_safe g.1 g.2⟩
    root0_stationary root1_stationary hps (normal_form g.1 g.2)
  · change PointwiseStellarAlgebra.Good 0
      ⟨root0.value 0,root1.value 0,p.value 0,(normal g.1 g.2).value 0⟩
    rewrite [root0_value,root1_value,normal_value]
    exact base_good 0 _ _ (by simpa only [Rat.zero_mul] using normal_unit 0 g.1 g.2) hnx hp hz
  · change 0<(1-0)*((p.value 0).y-0)-(0-0)*((p.value 0).x-0)
    grind
  · exact normal_z_reference g.1 g.2

/-- Every actual face in the recursive source fan satisfies the invariant
consumed by the actual analytic body checker. -/
theorem fan_oriented (previous : E3) (g : Gradient) (gs : List Gradient)
    (hSafe : previous.Safe) (hStationary : Stationary previous.jet)
    (hx : (previous.value 0).x=1/2)
    (hp : dot3 (previous.value 0) (normalValue 0 g.1 g.2)=0)
    (ho : ReferenceOrder (previous.value 0).y g gs)
    (ht : (terminal g gs).1=0) :
    ∀ f, f∈fan previous g gs → Oriented f := by
  induction gs generalizing previous g with
  | nil =>
    intro f hf
    have he : f=base previous (normal g.1 g.2) := by
      simpa only [fan,List.mem_singleton] using hf
    subst f
    exact base_oriented previous g hSafe hStationary hp ht ho
  | cons next rest ih =>
    rcases ho with ⟨hadj,hy,horder⟩
    let p := sourcePoint g.1 g.2 next.1 next.2
    have hs : p.Safe := sourcePoint_safe g.1 g.2 next.1 next.2 hadj
    have hst : Stationary p.jet := sourcePoint_stationary g.1 g.2 next.1 next.2 hadj
    have hv : p.value 0=referencePoint g.1 g.2 next.1 next.2 :=
      sourcePoint_reference g.1 g.2 next.1 next.2 hadj
    have hpx : (p.value 0).x=1/2 := by rewrite [hv]; rfl
    have hpy : (p.value 0).y<(previous.value 0).y := by rewrite [hv]; exact hy
    have hpi : dot3 (p.value 0) (normalValue 0 g.1 g.2)=0 ∧
        dot3 (p.value 0) (normalValue 0 next.1 next.2)=0 := by
      have hd : p.DefinedAt (0*0) := by
        simpa only [Rat.zero_mul] using e3_defined_zero p hs
      have hi := sourcePoint_incidence 0 g.1 g.2 next.1 next.2 hd
      simpa only [Rat.zero_mul] using hi
    have htailorder : ReferenceOrder (p.value 0).y next rest := by
      rewrite [hv]
      exact horder
    have htail := ih p next hs hst hpx hpi.2 htailorder ht
    intro f hf
    change f∈left previous p (normal g.1 g.2)::right previous p (normal g.1 g.2)::fan p next rest at hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact left_oriented previous p g hSafe hs hStationary hst hx hpx hp hpi.1 hpy
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact right_oriented previous p g hSafe hs hStationary hst hx hpx hp hpi.1 hpy
      · exact htail f hf

/-- Initial structural geometry is derived from the flat-root equation and
explicit scalar reference ordering, rather than supplied as an Oriented field. -/
theorem flat_fan_oriented (y : Rat) (g : Gradient) (gs : List Gradient)
    (ho : ReferenceOrder y g gs) (hf : g.1/2+g.2*y=0)
    (ht : (terminal g gs).1=0) :
    ∀ f, f∈fan (flatRoot y) g gs → Oriented f :=
  fan_oriented (flatRoot y) g gs (flatRoot_safe y) (flatRoot_stationary y)
    rfl (flatRoot_incidence 0 y g.1 g.2 hf) ho ht

/-- The actual finite analytic/domain/error/sign certificate exists for the
literal fan. Every required safe expression and reference area sign was
proved from the stated scalar input conditions. -/
theorem flat_fan_certificate (y : Rat) (g : Gradient) (gs : List Gradient)
    (ho : ReferenceOrder y g gs) (hf : g.1/2+g.2*y=0)
    (ht : (terminal g gs).1=0) :
    ∃ cert, checkBody (fan (flatRoot y) g gs)=some cert ∧
      SemanticBounds (fan (flatRoot y) g gs) cert := by
  obtain ⟨cert,hc⟩ := checkBody_complete _ (flat_fan_oriented y g gs ho hf ht)
  exact ⟨cert,hc,checkBody_sound _ cert hc⟩

/-- Actual fan construction, computed certificate and ordinary-parameter
spatial area are now composed without a seed-geometry or checkBody premise. -/
theorem flat_fan_spatial_certificate (y : Rat) (g : Gradient) (gs : List Gradient)
    (ho : ReferenceOrder y g gs) (hf : g.1/2+g.2*y=0)
    (ht : (terminal g gs).1=0) :
    ∃ cert, checkBody (fan (flatRoot y) g gs)=some cert ∧
      SemanticBounds (fan (flatRoot y) g gs) cert ∧
      ∀ s, InDomain cert.domain (s*s) →
        ∀ f, f∈fan (flatRoot y) g gs →
          PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
          (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
          0<value (s*s) (physicalArea f) ∧
          IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
          ∀ A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  obtain ⟨cert,hc,hsem⟩ := flat_fan_certificate y g gs ho hf ht
  exact ⟨cert,hc,hsem,fun s hu => checked_flat_fan_spatial_area s y g gs cert hc hu hf ht⟩

end ConvexUnfolding.SectionC.SourceFanJets
