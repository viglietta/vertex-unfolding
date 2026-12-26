module

public import ConvexUnfolding.Polyhedron.Source.SourceReferencePlanes

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Exact evaluation of the actual macro-rooted source fan at the reference
parameter, and supporting-facet inequalities on all source-patch vertices.
This does not assert support against the fixed body or at nonzero parameter. -/

@[expose] public section
namespace ConvexUnfolding.SectionD.SourceFanReferenceSupport
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionC
open SourceReferenceGradients SourceSlopeOrder SourceFanGeometry SourceRootedFan
  SourceRootAdapter SourceConstructor SourceFinitePrecision SourcePlacement SourcePlacementInputs
  SourceCurvatureCycle SourcePlaneLiteral SourcePlaneJets PointwiseEvaluation
  LiteralStellarBirth CircuitProgram MacroCircuitLift ExprSafety
  SourceChainSupport SourceReferencePlanes

inductive Face where
  | left (a b : Sample)
  | right (a b : Sample)
  | base (a : Sample)

def Face.piece : Face → Piece
  | .left a b | .right a b => edgePiece a b
  | .base a => terminalPiece a

def Face.facet : Face → PointwiseStellarAlgebra.Facet
  | .left a b =>
      let g := edgeGradient a b
      ⟨samplePoint a,origin,samplePoint b,⟨g.1,g.2,1⟩⟩
  | .right a b =>
      let g := edgeGradient a b
      ⟨port,samplePoint a,samplePoint b,⟨-g.1,g.2,1⟩⟩
  | .base a => ⟨origin,port,samplePoint a,⟨0,(terminalGradient a).2,1⟩⟩

def Face.Sign : Face → Prop
  | .left b c | .right b c => (edgeGradient b c).1<0
  | .base b => (terminalGradient b).1=0

def faces (a : Sample) : List Sample → List Face
  | [] => [.base a]
  | b::bs => .left a b::.right a b::faces b bs

def signedSide (f : PointwiseStellarAlgebra.Facet) (p : Q3) : Rat :=
  dot3 (sub3 p f.p0) f.normal

def VertexSupport (f : PointwiseStellarAlgebra.Facet) (vs : List Q3) : Prop :=
  ∀ p, p∈vs → signedSide f p≤0 ∧
    (signedSide f p=0 ↔ p=f.p0 ∨ p=f.p1 ∨ p=f.p2)

theorem face_piece_mem (a : Sample) (bs : List Sample) (f : Face)
    (hf : f∈faces a bs) : f.piece∈pieces a bs := by
  induction bs generalizing a with
  | nil =>
    have he : f=.base a := List.mem_singleton.mp hf
    subst f
    exact List.mem_cons_self
  | cons b bs ih =>
    change f∈Face.left a b::Face.right a b::faces b bs at hf
    rcases List.mem_cons.mp hf with he|ht
    · subst f; exact List.mem_cons_self
    · rcases List.mem_cons.mp ht with he|ht
      · subst f; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih b ht)

theorem face_x_sign (a : Sample) (bs : List Sample) (ho : YOrder a bs)
    (hr : PositiveReliefs a bs) (f : Face) (hf : f∈faces a bs) : f.Sign := by
  induction bs generalizing a with
  | nil =>
    have he : f=.base a := List.mem_singleton.mp hf
    subst f
    rfl
  | cons b bs ih =>
    have hx := positive_relief_edge_x a b (yorder_positive a (b::bs) ho)
      (yorder_positive b bs ho.2) ho.1 hr.1
    change f∈Face.left a b::Face.right a b::faces b bs at hf
    rcases List.mem_cons.mp hf with he|ht
    · subst f; exact hx
    · rcases List.mem_cons.mp ht with he|ht
      · subst f; exact hx
      · exact ih b ho.2 hr.2 ht

theorem left_side (a b : Sample) (p : Q3) (ha : planeValue (edgeGradient a b) a=0) :
    signedSide (Face.left a b).facet p=leftValue (edgeGradient a b) p := by
  unfold signedSide Face.facet leftValue planeValue samplePoint dot3 sub3 at *
  grind

theorem right_side (a b : Sample) (p : Q3) :
    signedSide (Face.right a b).facet p=rightValue (edgeGradient a b) p := by
  unfold signedSide Face.facet rightValue port dot3 sub3
  grind

theorem base_side (a : Sample) (p : Q3) :
    signedSide (Face.base a).facet p=leftValue (terminalGradient a) p := by
  unfold signedSide Face.facet leftValue terminalGradient origin dot3 sub3
  grind

/-- Actual left/right/base reference triangles support precisely their
three own vertices within the complete source-patch vertex list. -/
theorem reference_support (a : Sample) (bs : List Sample) (ho : YOrder a bs)
    (hr : PositiveReliefs a bs) (hs : SlopeOrder a bs) :
    ∀ f, f∈faces a bs → VertexSupport f.facet (vertices (a::bs)) := by
  intro f hf
  have hq := face_piece_mem a bs f hf
  have hc := chain_support a bs ho hs f.piece hq
  have hx := face_x_sign a bs ho hr f hf
  cases f with
  | left b c =>
    have hb : b∈a::bs := piece_endpoints_mem a bs _ hq b (by simp [Face.piece,edgePiece])
    have hi : planeValue (edgeGradient b c) b=0 :=
      (hc b hb).2.mpr (by simp [Face.piece,edgePiece])
    intro p hp
    rw [left_side b c p hi]
    have h := left_piece_support (edgePiece b c) _ hc hx p hp
    simp only [edgePiece] at h
    refine ⟨h.1,?_⟩
    change leftValue (edgeGradient b c) p=0 ↔
      p=samplePoint b ∨ p=origin ∨ p=samplePoint c
    rw [h.2]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · intro he
      rcases he with he|⟨d,hd,he⟩
      · exact Or.inr (Or.inl he)
      · rcases hd with hd|hd
        · subst d; exact Or.inl he
        · subst d; exact Or.inr (Or.inr he)
    · intro he
      rcases he with he|he|he
      · exact Or.inr ⟨b,Or.inl rfl,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨c,Or.inr rfl,he⟩
  | right b c =>
    intro p hp
    rw [right_side]
    have h := right_piece_support (edgePiece b c) _ hc hx p hp
    simp only [edgePiece] at h
    refine ⟨h.1,?_⟩
    change rightValue (edgeGradient b c) p=0 ↔
      p=port ∨ p=samplePoint b ∨ p=samplePoint c
    rw [h.2]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · intro he
      rcases he with he|⟨d,hd,he⟩
      · exact Or.inl he
      · rcases hd with hd|hd
        · subst d; exact Or.inr (Or.inl he)
        · subst d; exact Or.inr (Or.inr he)
    · intro he
      rcases he with he|he|he
      · exact Or.inl he
      · exact Or.inr ⟨b,Or.inl rfl,he⟩
      · exact Or.inr ⟨c,Or.inr rfl,he⟩
  | base b =>
    intro p hp
    rw [base_side]
    have h := base_piece_support (terminalPiece b) _ hc hx p hp
    simp only [terminalPiece] at h
    refine ⟨h.1,?_⟩
    change leftValue (terminalGradient b) p=0 ↔ p=origin ∨ p=port ∨ p=samplePoint b
    rw [h.2]
    simp only [List.mem_singleton,exists_eq_left]

/-- This is equality with the evaluated literal independent-plane fan,
including all corner orders and reflected normals. -/
theorem fan_reference_values (previous : E3) (a : Sample) (bs : List Sample)
    (hp : previous.value 0=samplePoint a) (ho : YOrder a bs) (hs : SlopeOrder a bs) :
    (fan previous (firstGradient a bs) (tailGradients a bs)).map (fun f => f.value 0)=
      (faces a bs).map Face.facet := by
  induction bs generalizing previous a with
  | nil =>
    simp only [firstGradient,tailGradients,fan,faces,List.map_cons,List.map_nil,
      base,EFacet.value,hp,root0_value,root1_value,normal_value,normal_reference,Face.facet]
    rfl
  | cons b bs ih =>
    have hg : (edgeGradient a b).2≠(firstGradient b bs).2 := by have h := hs.1; grind
    let p := sourcePoint (edgeGradient a b).1 (edgeGradient a b).2
      (firstGradient b bs).1 (firstGradient b bs).2
    have hv : p.value 0=samplePoint b :=
      (sourcePoint_reference _ _ _ _ hg).trans (adjacent_referencePoint a b bs ho hg)
    have ht := ih p b hv ho.2 hs.2
    change (fan previous (edgeGradient a b) (referenceGradients b bs)).map _=_
    rw [referenceGradients_decomposition]
    simp only [fan,List.map_cons,faces]
    rw [ht]
    simp only [left,right,EFacet.value,hp,hv,root0_value,root1_value,
      reflectX_value,normal_value,normal_reference,Face.facet,reflectXValue,origin,port,p]

/-- Macro root ASTs are retained; only their proved ordinary values are
used to identify the reference triangles. -/
theorem macro_source_reference_values (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env) (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    (macroSourceFan env T L weights (initialBits T weights.length L)).map (fun f => f.value 0)=
      (faces (rootY,0) (sourceHeights T L weights (initialBits T weights.length L))).map Face.facet := by
  have hv := macro_roots_value env hrun 0
  rw [macroSourceFan,rootedFan_values 0 _ _ _ (flatRoot rootY) _ _ hv.1 hv.2.1 hv.2.2.1]
  exact fan_reference_values _ _ _ rfl (actual_heights_order T L weights hN hT _)
    (actual_slope_order T L weights hN hT hw hs)

/-- The actual literal source fan supports all its reference source and
port vertices, with equality exactly at each triangle's own corners. -/
theorem actual_source_fan_reference_support (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env) (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    ∀ f, f∈macroSourceFan env T L weights (initialBits T weights.length L) →
      VertexSupport (f.value 0)
        (vertices ((rootY,0)::sourceHeights T L weights (initialBits T weights.length L))) := by
  intro f hf
  have hm : f.value 0∈(macroSourceFan env T L weights (initialBits T weights.length L)).map
      (fun f => f.value 0) := List.mem_map.mpr ⟨f,hf,rfl⟩
  rw [macro_source_reference_values env hrun T L weights hN hT hw hs] at hm
  obtain ⟨face,hface,he⟩ := List.mem_map.mp hm
  rw [←he]
  exact reference_support _ _ (actual_heights_order T L weights hN hT _)
    (actual_positive_reliefs T L weights hN hT hw hs)
    (actual_slope_order T L weights hN hT hw hs) face hface

theorem actual_source_fan_reference_strict (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env) (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) (f : EFacet)
    (hf : f∈macroSourceFan env T L weights (initialBits T weights.length L))
    (p : Q3) (hp : p∈vertices ((rootY,0)::sourceHeights T L weights (initialBits T weights.length L)))
    (h0 : p≠(f.value 0).p0) (h1 : p≠(f.value 0).p1) (h2 : p≠(f.value 0).p2) :
    signedSide (f.value 0) p<0 := by
  have h := actual_source_fan_reference_support env hrun T L weights hN hT hw hs f hf p hp
  have hn : signedSide (f.value 0) p≠0 := by
    intro he
    rcases h.2.mp he with he|he|he
    · exact h0 he
    · exact h1 he
    · exact h2 he
  grind

end ConvexUnfolding.SectionD.SourceFanReferenceSupport
