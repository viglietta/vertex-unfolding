module

public import ConvexUnfolding.Polyhedron.PointwiseStellarHistory

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Actual emitted-normal geometry identifies the computed rational area with the
positive square root of the physical cross-product norm throughout the checked
domain. The seed's pointwise plane geometry remains an explicit hypothesis. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.PointwiseSpatialArea
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open ConvexUnfolding.SectionC.DividedDifference
open ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.LiteralStellarHistory
open ConvexUnfolding.SectionC.LiteralBodyCertificate
open ConvexUnfolding.SectionC.PointwiseEvaluation
open ConvexUnfolding.SectionC.PointwiseStellarHistory
open ConvexUnfolding.SectionC.AnalyticCircuit
open ConvexUnfolding.SectionC.StellarOrientation
open ConvexUnfolding.SectionC.StellarHistoryJet (Step)

 theorem point_coordinates_defined (u : Rat) (p : E3)
    (h : ∀ c, c∈pointCoordinates p → ∃ v, c.circuit.eval u=some v) : p.DefinedAt u := by
  have hx := h (coordinateRecord p.x) (by simp [pointCoordinates])
  have hy := h (coordinateRecord p.y) (by simp [pointCoordinates])
  have hz := h (coordinateRecord p.z) (by simp [pointCoordinates])
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  obtain ⟨z,hz⟩ := hz
  exact ⟨(eval_defined u p.x x hx).1,(eval_defined u p.y y hy).1,(eval_defined u p.z z hz).1⟩

 theorem body_defined (fs : List EFacet) (cert : Certificate) (hc : checkBody fs=some cert)
    (u : Rat) (hu : InDomain cert.domain u) : ∀ f, f∈fs → f.DefinedAt u := by
  have hb := checkBody_sound fs cert hc u hu
  intro f hfm
  have hp : ∀ p, p=f.p0 ∨ p=f.p1 ∨ p=f.p2 → p.DefinedAt u := by
    intro p hpm
    apply point_coordinates_defined u p
    intro c hcm
    have hcfs : c∈coordinates fs := by
      apply List.mem_flatMap.mpr
      refine ⟨f,hfm,?_⟩
      rcases hpm with rfl | rfl | rfl <;> simp only [List.mem_append] <;> grind only
    obtain ⟨v,hv,herr⟩ := hb.1 c hcfs
    exact ⟨v,hv⟩
  have hn : f.normal.DefinedAt u := by
    have hx := hb.2.1 f.normal.x (List.mem_flatMap.mpr ⟨f,hfm,by simp⟩)
    have hy := hb.2.1 f.normal.y (List.mem_flatMap.mpr ⟨f,hfm,by simp⟩)
    have hz := hb.2.1 f.normal.z (List.mem_flatMap.mpr ⟨f,hfm,by simp⟩)
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    obtain ⟨z,hz⟩ := hz
    exact ⟨(eval_defined u f.normal.x x hx).1,(eval_defined u f.normal.y y hy).1,
      (eval_defined u f.normal.z z hz).1⟩
  exact ⟨hp f.p0 (by simp),hp f.p1 (by simp),hp f.p2 (by simp),hn⟩

 theorem body_area_positive (fs : List EFacet) (cert : Certificate) (hc : checkBody fs=some cert)
    (u : Rat) (hu : InDomain cert.domain u) (f : EFacet) (hf : f∈fs) :
    (physicalArea f).eval u=some (value u (physicalArea f)) ∧ 0<value u (physicalArea f) := by
  have hb := checkBody_sound fs cert hc u hu
  obtain ⟨v,hv,hpos⟩ := hb.2.2 ⟨physicalArea f,true⟩ (List.mem_flatMap.mpr ⟨f,hf,by simp⟩)
  change (physicalArea f).eval u=some v at hv
  change 0<v at hpos
  have he := (eval_defined u (physicalArea f) v hv).2
  exact ⟨by rw [he]; exact hv,by rw [he]; exact hpos⟩

/-- Rational characterization of the ordinary Euclidean triangle area: the
nonnegative number whose doubled square equals the physical cross-product
norm square. Existence and uniqueness, rather than a bare equality of squares,
are proved below for the actual returned rational value. -/
def IsSpatialArea (s : Rat) (f : EFacet) (A : Rat) : Prop :=
  let F := f.value (s*s)
  0≤A ∧ (2*A)*(2*A)=
    sq3 (cross3 (physicalPoint s (sub3 F.p1 F.p0)) (physicalPoint s (sub3 F.p2 F.p0)))

/-- For the actual partial literal history, the computed positive area is the
unique nonnegative spatial area. Unit normals and both plane incidences also
hold at that ordinary parameter, not just in the first jet. -/
theorem literal_history_spatial_area (s : Rat) (fs : List EFacet) (ss : List Step)
    (out : List EFacet) (cert : Certificate)
    (hf : ∀ f, f∈fs → PointwiseStellarAlgebra.Good s (f.value (s*s)))
    (ho : history fs ss=some out) (hc : checkBody out=some cert)
    (hu : InDomain cert.domain (s*s)) :
    ∀ f, f∈out →
      PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
      (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
      0<value (s*s) (physicalArea f) ∧
      IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
      ∀ A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  have hd := body_defined out cert hc (s*s) hu
  have hg := history_pointwise s fs ss out hf ho hd
  intro f hfm
  have hgood := hg f hfm
  obtain ⟨heval,hpos⟩ := body_area_positive out cert hc (s*s) hu f hfm
  have harea := PointwiseEvaluation.physicalArea_value f (s*s)
  have hsquare := PointwiseStellarAlgebra.spatial_area_square s (f.value (s*s)) hgood
  have hpos' : 0<PointwiseStellarAlgebra.area (f.value (s*s))/2 := by rw [← harea]; exact hpos
  refine ⟨hgood,heval,hpos,?_,?_⟩
  · change 0≤value (s*s) (physicalArea f) ∧ _
    constructor
    · exact Rat.le_of_lt hpos
    · rw [harea,hsquare]
      grind
  · intro A hA
    rw [harea]
    exact PointwiseStellarAlgebra.spatial_area_unique s (f.value (s*s)) hgood hpos' A hA.1 hA.2

/-- Certificate existence is derived from the already proved literal first-jet
and sign history. Only the seed's full pointwise plane geometry is explicit. -/
theorem literal_history_spatial_certificate (fs : List EFacet) (ss : List Step) (out : List EFacet)
    (hf : ∀ f, f∈fs → Oriented f) (hs : ∀ st, st∈ss → PositiveBirth st.birth)
    (ho : history fs ss=some out) :
    ∃ cert, checkBody out=some cert ∧ SemanticBounds out cert ∧
      ∀ s, InDomain cert.domain (s*s) →
        (∀ f, f∈fs → PointwiseStellarAlgebra.Good s (f.value (s*s))) →
        ∀ f, f∈out →
          PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
          (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
          0<value (s*s) (physicalArea f) ∧
          IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
          ∀ A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  obtain ⟨cert,hc,hsem⟩ := literal_history_certificate fs ss out hf hs ho
  exact ⟨cert,hc,hsem,fun s hu hseed => literal_history_spatial_area s fs ss out cert hseed ho hc hu⟩

end ConvexUnfolding.SectionC.PointwiseSpatialArea
