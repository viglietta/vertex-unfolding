import VertexDecision.UniversalImprintBase

noncomputable section
namespace VertexDecision.Universal.Imprint
open Flare Tilt Branches Ten Ten.World UniversalWrite
open Decor (Seating Rims Weld Sound main)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {F : Type} {D : Board F} {flip : Weld D → Bool} {d : ℕ}
    {r : Rims flip} {a : Sound D} {L : ℚ} {α : ℕ → Turn}

open Cap Filter _root_.Topology
variable {g : F → V2 → V2} {s : Seating r a L} {σ : F → Stage}

theorem row_corners (s : Seating r a L) (d : ℕ) (α : ℕ → Turn) (g : F → V2 → V2)
    (w : Weld D) (j : Bool) (i : Fin (d+3)) :
    layout s d α g (.inr (w,j,i)) '' Lock.Plate.corners (Stock.rim L d (.inr (j,i))) =
      extras s d α g w j i.val := by
  rw [← Stock.shown_eq,Stock.Built.shape]
  simp only [layout,extras,Opening.copy,Opening.points,Opening.layout,
    Function.comp_def,Set.image_image]

theorem row_finite (s : Seating r a L) (d : ℕ) (α : ℕ → Turn) (g : F → V2 → V2)
    (w : Weld D) (j : Bool) (i : Fin (d+3)) : (extras s d α g w j i.val).Finite := by
  rw [← row_corners]
  exact (List.finite_toSet _).image _

theorem core_finite (r : Rims flip) (g : F → V2 → V2) (i : F) : (core r g i).Finite :=
  (List.finite_toSet _).image _

variable {w : Weld D} {j b : Bool} {i k : ℕ}

theorem row_pin (m : Rigid g) (h : Opening.Decorated d L α) (t : i ≤ d+2) :
    convexHull ℝ (extras s d α g w j i) ∩ convexHull ℝ (extras s d α g w j (i+1)) =
      {g (main flip w false) (localMap s w (Opening.layout d L α false j (i+1) 0))} := by
  apply StrictTree.move_inter (m _)
  exact Awning.pins (s.good w) _ _ (h.local_pin false j t)

theorem row_gap (m : Rigid g) (h : Opening.Decorated d L α)
    (t : i+2 ≤ k) (l : k ≤ d+3) :
    Disjoint (convexHull ℝ (extras s d α g w j i)) (convexHull ℝ (extras s d α g w j k)) := by
  rw [extras,extras,StrictTree.move_hull (m _),StrictTree.move_hull (m _)]
  exact Set.disjoint_image_of_injective (StrictTree.move_injective (m _))
    (Awning.clear (s.good w) _ _ (h.local_gap false j t l))

theorem row_other (m : Rigid g) (h : Opening.Decorated d L α)
    (t : i ≤ d+2) (l : k ≤ d+2) (e : j ≠ b) :
    Disjoint (convexHull ℝ (extras s d α g w j i)) (convexHull ℝ (extras s d α g w b k)) := by
  rw [extras,extras,StrictTree.move_hull (m _),StrictTree.move_hull (m _)]
  exact Set.disjoint_image_of_injective (StrictTree.move_injective (m _))
    (Awning.clear (s.good w) _ _ (h.other_row t l (.inr e)))

end VertexDecision.Universal.Imprint
