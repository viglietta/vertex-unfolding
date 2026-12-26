import VertexDecision.Cutouts
import VertexDecision.Stations

noncomputable section
namespace VertexDecision.Trace
open Flare Lock Lock.Plate
open scoped Classical

variable {s : ℝ}

theorem Tiny.tolerance (h : Tiny s) :
    0 < delta s ∧ delta s ≤ 1/10^12 ∧ 0 < (delta s)^2 ∧ (delta s)^2 ≤ 1/10^16 := by
  have a := grade_range h.1 h.sm
  have b : delta s ≤ 1/10^12 := by
    unfold delta
    nlinarith [h.1,h.2]
  exact ⟨a.1,b,sq_pos_of_pos a.1,by nlinarith [a.1]⟩

namespace Build
variable {U : Type} {D : U → Descriptor}

theorem define_rim {xs : List V2} {k w : ℝ}
    (p : 0 < w) (g : ExceedsWidth (outline xs) w)
    (h : Around (GoodSide (outline xs) k) 0 xs) : Perimeter (0::xs) :=
  ⟨wide_three g p,0,rfl,Along.mono h (fun _ _ a => a.1)⟩

theorem tile_first (s : ℝ) (a b c d : Label) :
    (ordinary s a b c d).head? = some (lead s a.owns) := by
  cases a <;> rfl

theorem Descriptor.ring (h : Tiny s) {d : Descriptor} (a : d.admissible) :
    Perimeter (d.outlineAt s) := by
  obtain ⟨p,q,u,v⟩ := h.tolerance
  cases d with
  | tile b c d e =>
    exact ⟨wide_three (ordinary_width h.sm b c d e) (by norm_num),_,tile_first _ _ _ _ _,
      ordinary_strict h.1 h.sm _ _ _ _⟩
  | station own f =>
    exact ⟨wide_three (station_width h.1 h.sm own (f := f) a) (by norm_num),
      _,rfl,station_strict h.1 h.sm own (f := f) a⟩
  | link =>
    exact define_rim (by norm_num) (link_width _) (link_strict_short u (v.trans (by norm_num)))
  | plank l =>
    exact ⟨wide_three (bar_width _) (by norm_num [thin]),0,rfl,bar_strict u v⟩
  | pendant =>
    exact define_rim (by norm_num) (pendant_width _) (pendant_strict_short p (q.trans (by norm_num)))

theorem tag_ring (h : Tiny s) : Perimeter (tagList s) := by
  obtain ⟨_,_,u,v⟩ := h.tolerance
  have a : 0 < 2*s := by linarith [h.1]
  have w := tag_width a ((delta s)^2)
  have g := tag_strict_short a u (v.trans (by norm_num))
  rw [← rim_set] at w g
  exact define_rim (by positivity) w g

theorem sheet_ring (h : Tiny s) (a : ∀ u, (D u).admissible) (x : U ⊕ Tags D) :
    Perimeter (sheet D s x) := by
  cases x with
  | inl u => exact Descriptor.ring h (a u)
  | inr _ => exact tag_ring h

theorem Descriptor.length (s : ℝ) {d : Descriptor} (a : d.admissible) :
    (d.outlineAt s).length ≤ 18 := by
  cases d with
  | tile u v x y => exact ordinary_bound (a := u) (b := v) (c := x) (d := y) s a
  | station o f => exact station_bound s o f
  | _ => simp [outlineAt,Lock.Plate.link,bar,Lock.Plate.pendant]

theorem sheet_bound (s : ℝ) (a : ∀ u, (D u).admissible) (x : U ⊕ Tags D) :
    (sheet D s x).length ≤ 18 := by
  cases x with
  | inl u => exact Descriptor.length s (a u)
  | inr _ => simp [sheet,tagList,rim]

end Build
end VertexDecision.Trace
