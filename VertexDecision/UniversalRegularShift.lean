import VertexDecision.UniversalRegularMask

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000


variable {δ : ℝ} {b : Mask}

def move (z : V2) := z - pin
def rim (δ : ℝ) (b : Mask) := (stock δ b).map move
def outline (δ : ℝ) (b : Mask) := Lock.Plate.corners (rim δ b)

theorem contour : outline δ b = move '' area δ b := by
  ext x
  simp [outline,rim,area,Lock.Plate.corners]

theorem shifted (s : Small δ) : Perimeter (rim δ b) := by
  have k : Perimeter (stock δ b) := convex s
  have u {x y} (e : StrictSide (area δ b) x y) :
      StrictSide (outline δ b) (move x) (move y) := by
    rw [contour]
    rintro _ ⟨z,hz,rfl⟩
    rcases e _ hz with rfl|rfl|n
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr (by simpa [move] using n))
  constructor
  · intro p q
    obtain ⟨z,hz,i,j⟩ := k.rich (p+pin) (q+pin)
    refine ⟨move z,List.mem_map_of_mem hz,?_,?_⟩
    · exact fun e => i (sub_eq_iff_eq_add.mp e)
    exact fun e => j (sub_eq_iff_eq_add.mp e)
  obtain ⟨p,hp,f⟩ := k.circuit
  exact ⟨move p,by rw [rim,List.head?_map,hp]; rfl,Trail.map move (fun _ _ => u) f⟩

theorem move_rigid (x y : V2) : sq2 (move x-move y) = sq2 (x-y) := by simp [move]

theorem move_point {p : V2} (k : p ∈ area δ b) : move p ∈ outline δ b := by
  rw [contour]
  exact Set.mem_image_of_mem _ k

theorem move_core {p : V2} (k : p ∈ convexHull ℝ (area δ b)) :
    move p ∈ convexHull ℝ (outline δ b) := by
  rw [contour,StrictTree.move_hull move_rigid]
  exact Set.mem_image_of_mem _ k

theorem zero : (0:V2) ∈ outline δ b := by
  rw [← sub_self pin]
  exact move_point (point δ b 0)

theorem width_at : ExceedsWidth (outline δ b) 1 := by
  intro n s
  have v : ExceedsWidth (area δ b) 1 := width
  obtain ⟨x,hx,y,hy,e⟩ := v n s
  exact ⟨_,move_point hx,_,move_point hy,by simpa [move] using e⟩

end VertexDecision.Universal.Regular
