module

public import ConvexUnfolding.Polyhedron.Source.SourceSlopeOrder

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Supporting lines of the actual finite source reference chain. The pieces
carry only solved gradients and their incident samples, with no correctness
fields. All support and strict off-piece inequalities are proved below. -/

@[expose] public section
namespace ConvexUnfolding.SectionD.SourceChainSupport
open Lean.Grind
open ConvexUnfolding.SectionC
open SourceReferenceGradients SourceSlopeOrder SourcePlaneJets SourceFanGeometry
  SourceRootedFan SourceConstructor SourceFinitePrecision SourcePrecisionBudget
  SourcePlacement SourcePlacementInputs

def planeValue (g : Gradient) (p : Sample) : Rat := g.1/2+g.2*p.1+p.2

structure Piece where
  gradient : Gradient
  endpoints : List Sample

def edgePiece (a b : Sample) : Piece := ⟨edgeGradient a b,[a,b]⟩
def terminalPiece (a : Sample) : Piece := ⟨terminalGradient a,[a]⟩

def pieces (a : Sample) : List Sample → List Piece
  | [] => [terminalPiece a]
  | b::bs => edgePiece a b::pieces b bs

def firstPiece (a : Sample) : List Sample → Piece
  | [] => terminalPiece a
  | b::_ => edgePiece a b

theorem pieces_gradients (a : Sample) (bs : List Sample) :
    (pieces a bs).map Piece.gradient=referenceGradients a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [pieces,List.map_cons,edgePiece,referenceGradients,ih]

theorem firstPiece_gradient (a : Sample) (bs : List Sample) :
    (firstPiece a bs).gradient=firstGradient a bs := by
  cases bs <;> rfl

theorem firstPiece_mem (a : Sample) (bs : List Sample) : firstPiece a bs∈pieces a bs := by
  cases bs <;> simp [firstPiece,pieces]

theorem piece_gradient_mem (a : Sample) (bs : List Sample) (q : Piece)
    (hq : q∈pieces a bs) : q.gradient∈referenceGradients a bs := by
  rw [←pieces_gradients]
  exact List.mem_map.mpr ⟨q,hq,rfl⟩

theorem yorder_mem_lt (a : Sample) (bs : List Sample) (ho : YOrder a bs)
    (p : Sample) (hp : p∈bs) : p.1<a.1 := by
  induction bs generalizing a with
  | nil => simp at hp
  | cons b bs ih =>
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ho.1
    · have h := ih b ho.2 hp
      have hba := ho.1
      grind

theorem piece_endpoints_mem (a : Sample) (bs : List Sample) (q : Piece)
    (hq : q∈pieces a bs) (p : Sample) (hp : p∈q.endpoints) : p∈a::bs := by
  induction bs generalizing a q p with
  | nil =>
    have he : q=terminalPiece a := List.mem_singleton.mp hq
    subst q
    exact hp
  | cons b bs ih =>
    change q∈edgePiece a b::pieces b bs at hq
    rcases List.mem_cons.mp hq with hqe|hqt
    · subst q
      change p∈[a,b] at hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with hpa|hpb <;> subst p <;> simp
    · exact List.mem_cons_of_mem a (ih b q hqt p hp)

/-- A plane through the comparison sample differs from another plane by
the slope difference times the displacement in the ordered y-coordinate. -/
theorem plane_difference (g h : Gradient) (b p : Sample)
    (hg : planeValue g b=0) (hh : planeValue h b=0) :
    planeValue g p=planeValue h p+(g.2-h.2)*(p.1-b.1) := by
  unfold planeValue at *
  grind

theorem plane_backward (g h : Gradient) (a b : Sample)
    (hga : planeValue g a=0) (hgb : planeValue g b=0) :
    planeValue h a=planeValue h b+(h.2-g.2)*(a.1-b.1) := by
  unfold planeValue at *
  grind

def Supports (q : Piece) (samples : List Sample) : Prop :=
  ∀ p, p∈samples → planeValue q.gradient p≤0 ∧
    (planeValue q.gradient p=0 ↔ p∈q.endpoints)

/-- Every solved edge or terminal piece supports the complete chain;
exactly its own endpoints attain equality. -/
theorem chain_support (a : Sample) (bs : List Sample)
    (ho : YOrder a bs) (hs : SlopeOrder a bs) :
    ∀ q, q∈pieces a bs → Supports q (a::bs) := by
  induction bs generalizing a with
  | nil =>
    intro q hq p hp
    have hq' : q=terminalPiece a := List.mem_singleton.mp hq
    have hp' : p=a := List.mem_singleton.mp hp
    subst q
    subst p
    have ha := terminalGradient_incidence a (by have h := yorder_positive a [] ho; grind)
    change planeValue (terminalGradient a) a≤0 ∧ (planeValue (terminalGradient a) a=0 ↔ a∈[a])
    change planeValue (terminalGradient a) a=0 at ha
    simp [ha]
  | cons b bs ih =>
    have hab : a.1≠b.1 := by have h := ho.1; grind
    have hg := edgeGradient_incidence a b hab
    have hga : planeValue (edgeGradient a b) a=0 := hg.1
    have hgb : planeValue (edgeGradient a b) b=0 := hg.2
    have htail := ih b ho.2 hs.2
    intro q hq p hp
    change q∈edgePiece a b::pieces b bs at hq
    rcases List.mem_cons.mp hq with hqe|hqt
    · subst q
      change planeValue (edgeGradient a b) p≤0 ∧
        (planeValue (edgeGradient a b) p=0 ↔ p∈[a,b])
      rcases List.mem_cons.mp hp with hpa|hpt
      · subst p; simp [hga]
      · rcases List.mem_cons.mp hpt with hpb|hps
        · subst p; simp [hgb]
        · have hyp := yorder_mem_lt b bs ho.2 p hps
          have hbplane : planeValue (firstGradient b bs) b=0 :=
            firstGradient_incidence b bs ho.2
          have hsupport := (htail (firstPiece b bs) (firstPiece_mem b bs) p
            (List.mem_cons_of_mem b hps)).1
          rw [firstPiece_gradient] at hsupport
          have hdiff := plane_difference (edgeGradient a b) (firstGradient b bs) b p hgb hbplane
          have hgap : 0<(edgeGradient a b).2-(firstGradient b bs).2 := by
            have h := hs.1
            grind
          have hdist : 0<b.1-p.1 := by grind
          have hprod := Rat.mul_pos hgap hdist
          have hstrict : planeValue (edgeGradient a b) p<0 := by grind
          have hpa : p≠a := by intro he; subst p; have h := ho.1; grind
          have hpb : p≠b := by intro he; subst p; grind
          constructor
          · exact Rat.le_of_lt hstrict
          · simp only [List.mem_cons,List.not_mem_nil,hpa,hpb,false_or]
            exact ⟨fun he => by grind,fun hf => False.elim hf⟩
    · rcases List.mem_cons.mp hp with hpa|hpt
      · subst p
        have hb := (htail q hqt b (by simp)).1
        have hy := firstGradient_y_max b bs hs.2 q.gradient (piece_gradient_mem b bs q hqt)
        have hgap : 0<(edgeGradient a b).2-q.gradient.2 := by
          have h := hs.1
          grind
        have hdist : 0<a.1-b.1 := by have h := ho.1; grind
        have hprod := Rat.mul_pos hgap hdist
        have hdiff := plane_backward (edgeGradient a b) q.gradient a b hga hgb
        have hstrict : planeValue q.gradient a<0 := by grind
        have hnot : a∉q.endpoints := by
          intro he
          have hm := piece_endpoints_mem b bs q hqt a he
          have hlt := yorder_mem_lt a (b::bs) ho a hm
          grind
        constructor
        · exact Rat.le_of_lt hstrict
        · exact ⟨fun he => by grind,fun he => False.elim (hnot he)⟩
      · exact htail q hqt p hpt

theorem chain_strict_off_piece (a : Sample) (bs : List Sample)
    (ho : YOrder a bs) (hs : SlopeOrder a bs) (q : Piece) (hq : q∈pieces a bs)
    (p : Sample) (hp : p∈a::bs) (hn : p∉q.endpoints) : planeValue q.gradient p<0 := by
  have h := chain_support a bs ho hs q hq p hp
  have he : planeValue q.gradient p≠0 := fun he => hn (h.2.mp he)
  grind

/-- Actual rounded source data discharge both ordering hypotheses. This
is reference support for the source chain, not global body support. -/
theorem actual_chain_support (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    ∀ q, q∈pieces (rootY,0)
      (sourceHeights T L weights (initialBits T weights.length L)) →
      Supports q ((rootY,0)::sourceHeights T L weights (initialBits T weights.length L)) :=
  chain_support _ _ (actual_heights_order T L weights hN hT _)
    (actual_slope_order T L weights hN hT hw hs)

end ConvexUnfolding.SectionD.SourceChainSupport
