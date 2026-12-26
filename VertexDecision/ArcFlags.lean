import VertexDecision.CornerArcs

noncomputable section
namespace VertexDecision.Compass
open Flare Plane Cell

def point (a b : V2) : Fin 4 → V2
  | 0 => a
  | 1 => one a b
  | 2 => two a b
  | 3 => b

theorem forms (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
  (by decide : ∀ k : Fin 4, k=0 ∨ k=1 ∨ k=2 ∨ k=3) i

variable {a b c d u : V2}

theorem Arc.length (e : Arc a b) (i : Fin 4) : sq2 (point a b i) = 1 := by
  rcases forms i with rfl|rfl|rfl|rfl
  · exact e.start
  · exact e.first.1
  · exact e.second.1
  · exact e.finish

theorem Arc.forward (e : Arc a b) (i : Fin 4) (n : i ≠ 3) :
    0 < det (point a b i) (point a b (i+1)) := by
  rcases forms i with rfl|rfl|rfl|rfl
  · exact e.first.2.2.1
  · exact e.first.2.2.2
  · exact e.second.2.2.2
  · contradiction

theorem Arc.outer_test (e : Arc a b) (i : Fin 4) (n : i ≠ 3)
    (hu : sq2 u = 1) (p : 0 < turn a b u) :
    0 < turn (point a b i) (point a b (i+1)) u := by
  obtain ⟨x,y,z⟩ := e.outer hu p
  rcases forms i with rfl|rfl|rfl|rfl
  · exact x
  · exact y
  · exact z
  · contradiction

theorem Arc.support (e : Arc a b) (i j : Fin 4) (l : j ≠ i) (r : j ≠ i+1) :
    0 < turn (point a b i) (point a b (i+1)) (point a b j) := by
  rcases forms i with rfl|rfl|rfl|rfl <;>
    rcases forms j with rfl|rfl|rfl|rfl <;>
    try first | exact (l (by decide)).elim | exact (r (by decide)).elim
  · exact e.first.2.1
  · exact e.front.1
  · rw [← Cell.rotate]; exact e.first.2.1
  · exact e.front.2
  · rw [← Cell.rotate]; exact e.second.2.1
  · rw [← Cell.rotate]; exact e.front.2
  · exact e.backward.1
  · exact e.backward.2

theorem Sector.external (e : Sector a b c d) (i j : Fin 4) (l : i ≠ 3) :
    0 < turn (point a b i) (point a b (i+1)) (point c d j) := by
  apply e.first.outer_test i l (e.other.length j)
  rcases forms j with rfl|rfl|rfl|rfl
  · exact e.mid1
  · exact e.gap.1
  · exact e.gap.2
  · exact e.mid2

theorem Sector.before (e : Sector a b c d) (j : Fin 4) (l : j ≠ 3) :
    0 < turn b c (point a b j) := by
  rcases forms j with rfl|rfl|rfl|rfl
  · exact e.seam.1
  · exact e.seam.2.1
  · exact e.seam.2.2.1
  · contradiction

theorem Sector.after (e : Sector a b c d) (j : Fin 4) (l : j ≠ 0) :
    0 < turn b c (point c d j) := by
  rcases forms j with rfl|rfl|rfl|rfl
  · contradiction
  · exact e.seam.2.2.2.1
  · exact e.seam.2.2.2.2.1
  · exact e.seam.2.2.2.2.2

end VertexDecision.Compass
