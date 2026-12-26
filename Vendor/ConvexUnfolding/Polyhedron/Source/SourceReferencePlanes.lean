module

public import ConvexUnfolding.Polyhedron.Source.SourceChainSupport
public import ConvexUnfolding.Polyhedron.Source.SourceCurvatureCycle

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
The source reference supporting lines lift to the literal left, reflected
right and terminal base planes, including strict opposite-port support. -/

@[expose] public section
namespace ConvexUnfolding.SectionD.SourceReferencePlanes
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionC
open SourceReferenceGradients SourceSlopeOrder SourceFanGeometry SourceRootedFan
  SourceConstructor SourceFinitePrecision SourcePlacement SourcePlacementInputs
  SourceCurvatureCycle SourceChainSupport

def leftValue (g : Gradient) (p : Q3) : Rat := g.1*p.x+g.2*p.y+p.z
def rightValue (g : Gradient) (p : Q3) : Rat := -g.1*(p.x-1)+g.2*p.y+p.z
def vertices (ps : List Sample) : List Q3 := origin::port::ps.map samplePoint

theorem left_sample (g : Gradient) (p : Sample) :
    leftValue g (samplePoint p)=planeValue g p := by
  unfold leftValue samplePoint planeValue
  grind

theorem right_sample (g : Gradient) (p : Sample) :
    rightValue g (samplePoint p)=planeValue g p := by
  unfold rightValue samplePoint planeValue
  grind

theorem left_origin (g : Gradient) : leftValue g origin=0 := by
  unfold leftValue origin
  grind

theorem left_port (g : Gradient) : leftValue g port=g.1 := by
  unfold leftValue port
  grind

theorem right_origin (g : Gradient) : rightValue g origin=g.1 := by
  unfold rightValue origin
  grind

theorem right_port (g : Gradient) : rightValue g port=0 := by
  unfold rightValue port
  grind

theorem samplePoint_injective (a b : Sample) : samplePoint a=samplePoint b ↔ a=b := by
  constructor
  · intro h
    apply Prod.ext
    · exact congrArg Q3.y h
    · exact congrArg Q3.z h
  · intro h; rw [h]

theorem sample_ne_origin (a : Sample) : samplePoint a≠origin := by
  intro h
  have hx := congrArg Q3.x h
  change (1/2:Rat)=0 at hx
  grind

theorem sample_ne_port (a : Sample) : samplePoint a≠port := by
  intro h
  have hx := congrArg Q3.x h
  change (1/2:Rat)=1 at hx
  grind

theorem origin_ne_port : origin≠port := by
  intro h
  have hx := congrArg Q3.x h
  change (0:Rat)=1 at hx
  grind

theorem left_piece_support (q : Piece) (ps : List Sample) (hc : Supports q ps)
    (hx : q.gradient.1<0) :
    ∀ p, p∈vertices ps → leftValue q.gradient p≤0 ∧
      (leftValue q.gradient p=0 ↔ p=origin ∨ ∃ a, a∈q.endpoints ∧ p=samplePoint a) := by
  intro p hp
  rcases List.mem_cons.mp hp with hpo|hpt
  · subst p
    simp [left_origin]
  · rcases List.mem_cons.mp hpt with hpp|hps
    · subst p
      rw [left_port]
      refine ⟨Rat.le_of_lt hx,?_⟩
      constructor
      · intro he; grind
      · intro he
        rcases he with he|⟨a,_,he⟩
        · exact False.elim (origin_ne_port he.symm)
        · exact False.elim (sample_ne_port a he.symm)
    · obtain ⟨a,ha,hpa⟩ := List.mem_map.mp hps
      subst p
      rw [left_sample]
      refine ⟨(hc a ha).1,?_⟩
      constructor
      · intro he
        exact Or.inr ⟨a,(hc a ha).2.mp he,rfl⟩
      · intro he
        rcases he with he|⟨b,hb,he⟩
        · exact False.elim (sample_ne_origin a he)
        · have hab := (samplePoint_injective a b).mp he
          subst b
          exact (hc a ha).2.mpr hb

theorem right_piece_support (q : Piece) (ps : List Sample) (hc : Supports q ps)
    (hx : q.gradient.1<0) :
    ∀ p, p∈vertices ps → rightValue q.gradient p≤0 ∧
      (rightValue q.gradient p=0 ↔ p=port ∨ ∃ a, a∈q.endpoints ∧ p=samplePoint a) := by
  intro p hp
  rcases List.mem_cons.mp hp with hpo|hpt
  · subst p
    rw [right_origin]
    refine ⟨Rat.le_of_lt hx,?_⟩
    constructor
    · intro he; grind
    · intro he
      rcases he with he|⟨a,_,he⟩
      · exact False.elim (origin_ne_port he)
      · exact False.elim (sample_ne_origin a he.symm)
  · rcases List.mem_cons.mp hpt with hpp|hps
    · subst p
      simp [right_port]
    · obtain ⟨a,ha,hpa⟩ := List.mem_map.mp hps
      subst p
      rw [right_sample]
      refine ⟨(hc a ha).1,?_⟩
      constructor
      · intro he
        exact Or.inr ⟨a,(hc a ha).2.mp he,rfl⟩
      · intro he
        rcases he with he|⟨b,hb,he⟩
        · exact False.elim (sample_ne_port a he)
        · have hab := (samplePoint_injective a b).mp he
          subst b
          exact (hc a ha).2.mpr hb

theorem base_piece_support (q : Piece) (ps : List Sample) (hc : Supports q ps)
    (hx : q.gradient.1=0) :
    ∀ p, p∈vertices ps → leftValue q.gradient p≤0 ∧
      (leftValue q.gradient p=0 ↔ p=origin ∨ p=port ∨ ∃ a, a∈q.endpoints ∧ p=samplePoint a) := by
  intro p hp
  rcases List.mem_cons.mp hp with hpo|hpt
  · subst p; simp [left_origin]
  · rcases List.mem_cons.mp hpt with hpp|hps
    · subst p; simp [left_port,hx]
    · obtain ⟨a,ha,hpa⟩ := List.mem_map.mp hps
      subst p
      rw [left_sample]
      refine ⟨(hc a ha).1,?_⟩
      constructor
      · intro he
        exact Or.inr (Or.inr ⟨a,(hc a ha).2.mp he,rfl⟩)
      · intro he
        rcases he with he|he|⟨b,hb,he⟩
        · exact False.elim (sample_ne_origin a he)
        · exact False.elim (sample_ne_port a he)
        · have hab := (samplePoint_injective a b).mp he
          subst b
          exact (hc a ha).2.mpr hb

/-- Positive actual reliefs fix the strict sign on every edge piece. -/
theorem piece_sign (a : Sample) (bs : List Sample) (ho : YOrder a bs)
    (hr : PositiveReliefs a bs) (q : Piece) (hq : q∈pieces a bs) :
    (∃ b c, q=edgePiece b c ∧ q.gradient.1<0) ∨
      (∃ b, q=terminalPiece b ∧ q.gradient.1=0) := by
  induction bs generalizing a with
  | nil =>
    have he : q=terminalPiece a := List.mem_singleton.mp hq
    exact Or.inr ⟨a,he,by rw [he]; rfl⟩
  | cons b bs ih =>
    change q∈edgePiece a b::pieces b bs at hq
    rcases List.mem_cons.mp hq with he|ht
    · refine Or.inl ⟨a,b,he,?_⟩
      rw [he]
      exact positive_relief_edge_x a b (yorder_positive a (b::bs) ho)
        (yorder_positive b bs ho.2) ho.1 hr.1
    · exact ih b ho.2 hr.2 ht

/-- All actual source reference pieces have the required support on every
source reference vertex and both fixed ports, with exact equality sets. -/
theorem actual_reference_planes (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    let ps := (rootY,0)::sourceHeights T L weights (initialBits T weights.length L)
    ∀ q, q∈pieces (rootY,0) ps.tail →
      (q.gradient.1<0 ∧
        (∀ p, p∈vertices ps → leftValue q.gradient p≤0 ∧
          (leftValue q.gradient p=0 ↔ p=origin ∨ ∃ a, a∈q.endpoints ∧ p=samplePoint a)) ∧
        (∀ p, p∈vertices ps → rightValue q.gradient p≤0 ∧
          (rightValue q.gradient p=0 ↔ p=port ∨ ∃ a, a∈q.endpoints ∧ p=samplePoint a))) ∨
      (q.gradient.1=0 ∧
        ∀ p, p∈vertices ps → leftValue q.gradient p≤0 ∧
          (leftValue q.gradient p=0 ↔ p=origin ∨ p=port ∨ ∃ a, a∈q.endpoints ∧ p=samplePoint a)) := by
  dsimp only
  intro q hq
  have hc := actual_chain_support T L weights hN hT hw hs q hq
  have hsign := piece_sign _ _ (actual_heights_order T L weights hN hT _)
    (actual_positive_reliefs T L weights hN hT hw hs) q hq
  rcases hsign with ⟨a,b,_,hx⟩|⟨a,_,hx⟩
  · exact Or.inl ⟨hx,left_piece_support q _ hc hx,right_piece_support q _ hc hx⟩
  · exact Or.inr ⟨hx,base_piece_support q _ hc hx⟩

end ConvexUnfolding.SectionD.SourceReferencePlanes
