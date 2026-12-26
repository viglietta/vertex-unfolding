module

public import ConvexUnfolding.Polyhedron.Source.SourceComparisonPyramid

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Reciprocal reference-support transfer for the actual source fan. The variable
source vertices/facets are quantified here; the remaining exterior checks
are precisely the fixed comparison pyramid and parent-plane inequalities.
These theorems do not assert that those fixed checks have been formalized. -/

set_option maxRecDepth 2000

@[expose] public section
namespace ConvexUnfolding.SectionE.SourceComparisonTransfer
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open SourceReferenceGradients SourceReferenceCurvature SourcePlacement SourcePlacementInputs
  SourceConstructor SourceFinitePrecision SourcePrecisionBudget SourceSlopeOrder
  SourceChainSupport SourceReferencePlanes SourceFanReferenceSupport
  SourceRootedFan SourceFanGeometry SourceCurvatureCycle SourcePlaneJets
  PointwiseStellarAlgebra SourceComparisonBounds SourceComparisonPyramid
  CircuitProgram LiteralStellarBirth

def ComparisonRegion (p : Q3) : Prop :=
  p.z≤0 ∧ leftValue sideGradient p≤0 ∧
    rightValue sideGradient p≤0 ∧ leftValue baseGradient p≤0

theorem comparison_base_reflection (p : Q3) :
    rightValue baseGradient p=leftValue baseGradient p := by
  unfold leftValue rightValue baseGradient
  grind

theorem plane_cone_support (g : Gradient)
    (hw : 0<parentWeight g ∧ 0≤sideWeight g ∧ 0≤baseWeight g)
    (p : Q3) (hp : ComparisonRegion p) :
    leftValue g p≤0 ∧ rightValue g p≤0 := by
  have h0 := Rat.mul_nonneg (Rat.le_of_lt hw.1) (show 0≤-p.z by have h := hp.1; grind)
  have hl := Rat.mul_nonneg hw.2.1 (show 0≤-leftValue sideGradient p by have h := hp.2.1; grind)
  have hr := Rat.mul_nonneg hw.2.1 (show 0≤-rightValue sideGradient p by have h := hp.2.2.1; grind)
  have hb := Rat.mul_nonneg hw.2.2 (show 0≤-leftValue baseGradient p by have h := hp.2.2.2; grind)
  have he := weights_identity g p
  rw [comparison_base_reflection] at he
  constructor <;> grind

theorem plane_cone_strict (g : Gradient)
    (hw : 0<parentWeight g ∧ 0≤sideWeight g ∧ 0≤baseWeight g)
    (p : Q3) (hp : ComparisonRegion p) (hz : p.z<0) :
    leftValue g p<0 ∧ rightValue g p<0 := by
  have h0 := Rat.mul_pos hw.1 (show 0< -p.z by grind)
  have hl := Rat.mul_nonneg hw.2.1 (show 0≤-leftValue sideGradient p by have h := hp.2.1; grind)
  have hr := Rat.mul_nonneg hw.2.1 (show 0≤-rightValue sideGradient p by have h := hp.2.2.1; grind)
  have hb := Rat.mul_nonneg hw.2.2 (show 0≤-leftValue baseGradient p by have h := hp.2.2.2; grind)
  have he := weights_identity g p
  rw [comparison_base_reflection] at he
  constructor <;> grind

theorem face_side_is_plane (a : Sample) (bs : List Sample)
    (ho : YOrder a bs) (hs : SlopeOrder a bs) (f : Face) (hf : f∈faces a bs)
    (p : Q3) :
    signedSide f.facet p=leftValue f.piece.gradient p ∨
      signedSide f.facet p=rightValue f.piece.gradient p := by
  have hq := face_piece_mem a bs f hf
  have hc := chain_support a bs ho hs f.piece hq
  cases f with
  | left b c =>
    have hb : b∈a::bs := piece_endpoints_mem a bs _ hq b (by simp [Face.piece,edgePiece])
    have hi : planeValue (edgeGradient b c) b=0 :=
      (hc b hb).2.mpr (by simp [Face.piece,edgePiece])
    exact Or.inl (left_side b c p hi)
  | right b c => exact Or.inr (right_side b c p)
  | base b => exact Or.inl (base_side b p)

/-- Complete source-facet support against any vertex in the fixed comparison
region. No source-size-dependent exterior scan remains in the premises. -/
theorem actual_source_support_from_comparison (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env) (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) (p : Q3) (hp : ComparisonRegion p) :
    ∀ f, f∈macroSourceFan env T L weights (initialBits T weights.length L) →
      signedSide (f.value 0) p≤0 := by
  intro f hf
  have hm : f.value 0∈(macroSourceFan env T L weights (initialBits T weights.length L)).map
      (fun f => f.value 0) := List.mem_map.mpr ⟨f,hf,rfl⟩
  rw [macro_source_reference_values env hrun T L weights hN hT hw hs] at hm
  obtain ⟨face,hface,he⟩ := List.mem_map.mp hm
  rw [←he]
  have hq := face_piece_mem _ _ face hface
  have hweights := actual_comparison_weights T L weights hN hT hw hs face.piece hq
  have hplanes := plane_cone_support face.piece.gradient hweights p hp
  have hside := face_side_is_plane _ _ (actual_heights_order T L weights hN hT _)
    (actual_slope_order T L weights hN hT hw hs) face hface p
  rcases hside with he|he <;> rw [he]
  · exact hplanes.1
  · exact hplanes.2

/-- The positive parent-plane coefficient preserves strictness whenever the
fixed vertex's parent height is negative. Shared root incidences are handled
by the already proved exact source-patch equality theorem. -/
theorem actual_source_strict_from_comparison (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env) (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) (p : Q3) (hp : ComparisonRegion p) (hz : p.z<0) :
    ∀ f, f∈macroSourceFan env T L weights (initialBits T weights.length L) →
      signedSide (f.value 0) p<0 := by
  intro f hf
  have hm : f.value 0∈(macroSourceFan env T L weights (initialBits T weights.length L)).map
      (fun f => f.value 0) := List.mem_map.mpr ⟨f,hf,rfl⟩
  rw [macro_source_reference_values env hrun T L weights hN hT hw hs] at hm
  obtain ⟨face,hface,he⟩ := List.mem_map.mp hm
  rw [←he]
  have hq := face_piece_mem _ _ face hface
  have hweights := actual_comparison_weights T L weights hN hT hw hs face.piece hq
  have hplanes := plane_cone_strict face.piece.gradient hweights p hp hz
  have hside := face_side_is_plane _ _ (actual_heights_order T L weights hN hT _)
    (actual_slope_order T L weights hN hT hw hs) face hface p
  rcases hside with he|he <;> rw [he]
  · exact hplanes.1
  · exact hplanes.2

/-- Allowed shared incidences are preserved. If the only zero-height
exterior points are the three roots, equality with a source plane occurs
exactly at that source triangle's own corners. -/
theorem actual_source_equality_from_comparison (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env) (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) (p : Q3) (hp : ComparisonRegion p)
    (hz : p.z=0 → p=origin ∨ p=port ∨ p=thirdRoot) :
    ∀ f, f∈macroSourceFan env T L weights (initialBits T weights.length L) →
      signedSide (f.value 0) p≤0 ∧
      (signedSide (f.value 0) p=0 ↔
        p=(f.value 0).p0 ∨ p=(f.value 0).p1 ∨ p=(f.value 0).p2) := by
  intro f hf
  by_cases hzero : p.z=0
  · have hmem : p∈vertices ((rootY,0)::
        sourceHeights T L weights (initialBits T weights.length L)) := by
      rcases hz hzero with he|he|he
      · rw [he]; simp [vertices]
      · rw [he]; simp [vertices]
      · rw [he]; simp [vertices,thirdRoot]
    exact actual_source_fan_reference_support env hrun T L weights hN hT hw hs f hf p hmem
  · have hneg : p.z<0 := by have h := hp.1; grind
    have hstrict := actual_source_strict_from_comparison env hrun T L weights hN hT hw hs p hp hneg f hf
    refine ⟨Rat.le_of_lt hstrict,?_⟩
    constructor
    · intro he; grind
    · intro hcorner
      have hcorners := actual_source_fan_reference_support env hrun T L weights hN hT hw hs f hf
      have hm : f.value 0∈(macroSourceFan env T L weights (initialBits T weights.length L)).map
          (fun f => f.value 0) := List.mem_map.mpr ⟨f,hf,rfl⟩
      rw [macro_source_reference_values env hrun T L weights hN hT hw hs] at hm
      obtain ⟨face,hface,he⟩ := List.mem_map.mp hm
      have hq := face_piece_mem _ _ face hface
      have hn : ∀ q, q∈(rootY,0)::sourceHeights T L weights (initialBits T weights.length L) → 0≤q.2 := by
        intro q hq
        rcases List.mem_cons.mp hq with he|ht
        · subst q; exact Rat.le_refl
        · exact Rat.le_of_lt (actual_height_positive T L weights hN hT hw hs q ht)
      have hc0 : 0≤face.facet.p0.z ∧ 0≤face.facet.p1.z ∧ 0≤face.facet.p2.z := by
        cases face with
        | left a b =>
          have ha := hn a (piece_endpoints_mem _ _ _ hq a (by simp [Face.piece,edgePiece]))
          have hb := hn b (piece_endpoints_mem _ _ _ hq b (by simp [Face.piece,edgePiece]))
          exact ⟨ha,Rat.le_refl,hb⟩
        | right a b =>
          have ha := hn a (piece_endpoints_mem _ _ _ hq a (by simp [Face.piece,edgePiece]))
          have hb := hn b (piece_endpoints_mem _ _ _ hq b (by simp [Face.piece,edgePiece]))
          exact ⟨Rat.le_refl,ha,hb⟩
        | base a =>
          have ha := hn a (piece_endpoints_mem _ _ _ hq a (by simp [Face.piece,terminalPiece]))
          exact ⟨Rat.le_refl,Rat.le_refl,ha⟩
      rw [he] at hc0
      rcases hcorner with he|he|he <;> rw [he] at hneg <;> grind

/-- Literal barycentric coefficients in the fixed comparison tetrahedron. -/
def apexWeight (p : Sample) : Rat := p.2/comparisonHeight
def rootWeight (p : Sample) : Rat := (p.1-apexWeight p*centerY)/rootY
def portWeight (p : Sample) : Rat := (1-apexWeight p-rootWeight p)/2

theorem positive_add_nonnegative (a b : Rat) (ha : 0<a) (hb : 0≤b) : 0<a+b := by
  grind

theorem vertex_weights (p : Sample) (hy : 0<p.1) (hu : p.1≤centerY)
    (hh : 0<p.2) (hroof : p.2*centerY<p.1*comparisonHeight) :
    0<apexWeight p ∧ 0<rootWeight p ∧ 0<portWeight p ∧
      2*portWeight p+rootWeight p+apexWeight p=1 := by
  have hr := rootY_positive
  have hc := fixed_center_bounds.1
  have hd : 0<rootY-centerY := by have h := fixed_center_bounds.2; grind
  have hH : 0<comparisonHeight := by decide +kernel
  have hA : 0<apexWeight p := by
    have h := Rat.mul_pos hh (CircuitBounds.inverse_positive comparisonHeight hH)
    unfold apexWeight
    grind
  have hAroof : apexWeight p*centerY<p.1 := by
    have hh' := Rat.mul_lt_mul_of_pos_right hroof (CircuitBounds.inverse_positive comparisonHeight hH)
    have hn : comparisonHeight≠0 := by grind
    have heq : (p.1*comparisonHeight)*(1/comparisonHeight)=p.1 := by grind
    rw [heq] at hh'
    unfold apexWeight
    grind
  have hA1 : apexWeight p<1 := by
    by_cases hn : apexWeight p<1
    · exact hn
    · have h := Rat.mul_nonneg (show 0≤apexWeight p-1 by grind) (Rat.le_of_lt hc)
      grind
  have hR : 0<rootWeight p := by
    have h := Rat.mul_pos (show 0<p.1-apexWeight p*centerY by grind)
      (CircuitBounds.inverse_positive rootY hr)
    unfold rootWeight
    grind
  have hsum : apexWeight p+rootWeight p<1 := by
    have h := Rat.mul_pos (show 0<1-apexWeight p by grind) hd
    have hi := Rat.mul_pos (show 0<(1-apexWeight p)*(rootY-centerY) by exact h)
      (CircuitBounds.inverse_positive rootY hr)
    have hn : rootY≠0 := by grind
    have hnonneg := Rat.mul_nonneg (show 0≤centerY-p.1 by grind)
      (Rat.le_of_lt (CircuitBounds.inverse_positive rootY hr))
    have heq : (1-apexWeight p)*(rootY-centerY)*(1/rootY)+
        (centerY-p.1)*(1/rootY)=1-apexWeight p-rootWeight p := by
      unfold rootWeight
      grind
    have hpos := positive_add_nonnegative _ _ hi hnonneg
    rw [heq] at hpos
    grind
  refine ⟨hA,hR,?_,?_⟩
  · unfold portWeight
    grind
  · unfold portWeight
    grind

theorem signedSide_barycentric (f : Facet) (p : Sample) :
    signedSide f (samplePoint p)=portWeight p*signedSide f origin+
      portWeight p*signedSide f port+rootWeight p*signedSide f thirdRoot+
      apexWeight p*signedSide f SourceComparisonPyramid.apex := by
  have hr : rootY≠0 := by have h := rootY_positive; grind
  have hH : comparisonHeight≠0 := by decide +kernel
  simp only [signedSide,dot3,sub3,samplePoint,origin,port,thirdRoot,SourceComparisonPyramid.apex,
    portWeight,rootWeight,apexWeight]
  grind

/-- Every retained fixed facet which supports the three source roots and is
strict at the comparison apex supports every actual inserted source vertex
strictly. The proof preserves all shared root incidences. -/
theorem actual_fixed_supports_sources (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) (f : Facet)
    (h0 : signedSide f origin≤0) (h1 : signedSide f port≤0)
    (h2 : signedSide f thirdRoot≤0) (hA : signedSide f SourceComparisonPyramid.apex<0) :
    ∀ p, p∈sourceHeights T L weights (initialBits T weights.length L) →
      signedSide f (samplePoint p)<0 := by
  intro p hp
  have h := actual_below_comparison T L weights hN hT hw hs p hp
  have hwts := vertex_weights p h.1 h.2.1 h.2.2.1 h.2.2.2
  have hmul0 := Rat.mul_nonneg (Rat.le_of_lt hwts.2.2.1) (show 0≤-signedSide f origin by grind)
  have hmul1 := Rat.mul_nonneg (Rat.le_of_lt hwts.2.2.1) (show 0≤-signedSide f port by grind)
  have hmul2 := Rat.mul_nonneg (Rat.le_of_lt hwts.2.1) (show 0≤-signedSide f thirdRoot by grind)
  have hmulA := Rat.mul_pos hwts.1 (show 0< -signedSide f SourceComparisonPyramid.apex by grind)
  rw [signedSide_barycentric]
  grind

end ConvexUnfolding.SectionE.SourceComparisonTransfer
