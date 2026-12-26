import VertexDecision.NearSides

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate

variable {s : ℝ} {a b c d : Label}

private theorem chord (h : Tiny s) (b : Label) :
    Short 11 (short s) (turn (lead s b.owns)) := by
  exact lt_trans (bevel_chord s h.1 h.sm b.owns) (by norm_num : ((5:ℝ)/2)^2 < 11^2)

theorem short_side (h : Tiny s) (a b c d : Label) (bond : a.bond = true) :
    Tight s (Lock.Plate.corners (ordinary s a b c d)) (short s) := by
  let y := turn (lead s b.owns)
  refine ⟨shortBack s, bend s (short s) y (delta s),?_,(shoulder_short h.1 h.sm).2,
    (joint_short h.1 h.sm (chord h b)).1⟩
  obtain ⟨pre,eq⟩ : ∃ pre, rear s a = pre ++ [shortBack s,short s] := by
    cases a
    · contradiction
    · contradiction
    · exact ⟨[untagged s,0],rfl⟩
    · exact ⟨[long s,longBack s,0],rfl⟩
  apply Adjacent.of_list (ordinary_strict h.1 h.sm a b c d) pre
    (before s (short s) y b.owns ++ (piece s b c).map turn ++
    (piece s c d).map (turn ∘ turn) ++ (piece s d a).map (turn ∘ turn ∘ turn))
  unfold ordinary
  rw [piece,eq,bond]
  simp only [List.append_assoc,List.cons_append,List.nil_append,after,ite_true,y,delta]

theorem long_side (h : Tiny s) (a b c d : Label) (own : b.owns = true) :
    Tight s (Lock.Plate.corners (ordinary s a b c d)) (turn (long s)) := by
  have e : b = .double := by cases b <;> first | rfl | contradiction
  subst b
  refine ⟨bend s (short s) (turn (long s)) (1-delta s),turn (longBack s),?_,
    (joint_short h.1 h.sm (chord h .double)).2,(shoulder_short h.1 h.sm).1.turn⟩
  apply Adjacent.of_list (ordinary_strict h.1 h.sm a .double c d)
    (rear s a ++ after s (short s) (turn (long s)) a.bond)
    ((piece s .double c).tail.tail.map turn ++
    (piece s c d).map (turn ∘ turn) ++ (piece s d a).map (turn ∘ turn ∘ turn))
  unfold ordinary
  rw [piece]
  simp only [List.append_assoc]
  rfl

theorem tile_peg (h : Tiny s) (a b c d : Label) (z : Bool)
    (req : (if z then a.owns else a.bond) = true) :
    Tight s (Lock.Plate.corners (ordinary s a b c d)) (coordinate s (some z)) := by
  cases z
  · exact short_side h _ _ _ _ req
  · have g := (long_side h d a b c req).rotate.rotate.rotate
    rwa [spin,spin,spin,fourth] at g

theorem tile_pegs (h : Tiny s) (a b c d : Label) (w : Pole) (z : Bool)
    (req : (Descriptor.tile a b c d).required (peg w (some z)) = true) :
    Tight s (Lock.Plate.corners (ordinary s a b c d))
      ((Descriptor.tile a b c d).atFlag s (peg w (some z))) := by
  rw [peg_at]
  simp only [peg_used,Option.some.injEq] at req
  cases w with
  | bottom => exact tile_peg h a b c d z req
  | right =>
    have g := (tile_peg h b c d a z req).rotate
    rwa [spin] at g
  | top =>
    have g := (tile_peg h c d a b z req).rotate.rotate
    rwa [spin,spin] at g
  | left =>
    have g := (tile_peg h d a b c z req).rotate.rotate.rotate
    rwa [spin,spin,spin] at g

end VertexDecision.Trace.Build
