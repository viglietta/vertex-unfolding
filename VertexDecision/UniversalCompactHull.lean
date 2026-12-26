import VertexDecision.UniversalCompactBase

noncomputable section
namespace VertexDecision.Universal.Compact
open Flare Regular

set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

private theorem two_corners {d : ℝ} (s : Regular.Small d) :
    Narrow.side d false 0 ∈ convexHull ℝ (Lock.Plate.corners (shape d)) ∧
    spin 3 (Narrow.side d true 3) ∈ convexHull ℝ (Lock.Plate.corners (shape d)) := by
  let t := (3/40)/(29/40-rise d)
  have den : 0 < 80+680*d := by linarith [s.pos]
  have small : rise d ≤ 7*d := (div_le_iff₀ den).mpr (by nlinarith [s.pos])
  have gap : 0 < 29/40-rise d := by linarith [s.cap]
  have ht : 0 ≤ t := div_nonneg (by norm_num) gap.le
  have hu : t ≤ 1 := (div_le_iff₀ gap).mpr (by linarith [s.cap])
  have wt : t*(29/40-rise d) = 3/40 := div_mul_cancel₀ _ gap.ne'
  have rs : rise d * (80+680*d) = 559*d := div_mul_cancel₀ _ den.ne'
  have x : -9/40 = t*(-7/8+rise d) + (1-t)*(-3/20) := by linarith only [wt]
  have y : -7/8+117/80*d = t*(-7/8+rise d) + (1-t)*(-7/8+33/40*d) := by
    linarith only [wt,congrArg (fun u => d*u) wt,congrArg (fun u => t*u) rs]
  have mix (p : V2) (h : p ∈ Lock.Plate.corners (shape d)) :
      t • apex d + (1-t) • p ∈ convexHull ℝ (Lock.Plate.corners (shape d)) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp [shape,Lock.Plate.corners]))
      (subset_convexHull ℝ _ h) ht (sub_nonneg.mpr hu) (by ring)
  constructor
  · convert mix (Narrow.side d false 1) (by simp [shape,Lock.Plate.corners]) using 1
    exact Prod.ext x y
  convert mix (spin 3 (Narrow.side d true 2)) (by simp [shape,Lock.Plate.corners]) using 1
  apply Prod.ext
  · simpa [spin,turn,apex,Narrow.side,Narrow.profile,Fin.reduceSub] using y
  simpa [spin,turn,apex,Narrow.side,Narrow.profile,Fin.reduceSub] using x

private theorem contains_tile {d : ℝ} (s : Regular.Small d) :
    convexHull ℝ (region d (some false) (some false) none (some true)) ⊆
      convexHull ℝ (Lock.Plate.corners (shape d)) := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro p hp
  have mid : Narrow.side d true 1 = pin := by
    simp [Narrow.side,Narrow.profile,pin,Fin.reduceSub]
  have mid' : Narrow.side d false 2 = pin := rfl
  change p ∈ [Narrow.side d false 0,Narrow.side d false 1,Narrow.side d false 2,
    Narrow.side d false 3,turn (Narrow.side d false 0),turn (Narrow.side d false 1),
    turn (Narrow.side d false 2),turn (Narrow.side d false 3),spin 2 pin,
    spin 3 (Narrow.side d true 0),spin 3 (Narrow.side d true 1),
    spin 3 (Narrow.side d true 2),spin 3 (Narrow.side d true 3)] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false,mid,mid'] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (two_corners s).1
  all_goals first
    | exact (two_corners s).2
    | exact subset_convexHull ℝ _ (by simp [Lock.Plate.corners,shape])

theorem expanded {d : ℝ} (s : Regular.Small d) (M : Regular.Mask) :
    convexHull ℝ (Regular.outline d M) ⊆ convexHull ℝ (Lock.Plate.corners (rim d M)) := by
  unfold rim
  cases h : choice M with
  | none => exact Set.Subset.rfl
  | some i =>
    obtain ⟨a,b,c,e⟩ := chosen h
    have corners : Lock.Plate.corners (cut d i) = move '' (spin i '' Lock.Plate.corners (shape d)) := by
      rw [Set.image_image]
      ext z
      simp [Lock.Plate.corners,cut]
    change _ ⊆ convexHull ℝ (Lock.Plate.corners (cut d i))
    rw [contour,at_side i,through,a,b,c,e,corners,StrictTree.move_hull move_rigid,
      StrictTree.move_hull move_rigid,StrictTree.move_hull (iso i),StrictTree.move_hull (iso i)]
    exact Set.image_mono (Set.image_mono (contains_tile s))

end VertexDecision.Universal.Compact
