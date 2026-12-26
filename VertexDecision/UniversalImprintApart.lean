import VertexDecision.UniversalImprintLinks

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

theorem final_adj (flip : Weld D → Bool) (w : Weld D) (j : Bool) (i : Fin (d+3))
    (q : i.val+1 = d+3) :
    (Decor.graph d flip).Adj (.inr (w,j,i)) (.inl (main flip w false)) := by
  refine ⟨.inr (w,j,i),.inl ⟨rfl,?_⟩⟩
  change Decor.copy flip w (Stock.node d j (i.val+1)) = _
  rw [Stock.node,dite_eq_right (by omega)]
  rfl

theorem near_adj (flip : Weld D → Bool) (w : Weld D) (j : Bool) (i k : Fin (d+3))
    (q : i.val+1 = k.val) :
    (Decor.graph d flip).Adj (.inr (w,j,i)) (.inr (w,j,k)) := by
  refine ⟨.inr (w,j,i),.inl ⟨rfl,?_⟩⟩
  change Decor.copy flip w (Stock.node d j (i.val+1)) = _
  rw [q,Stock.node,dite_eq_left k.isLt]
  rfl

theorem separated (m : Base r g σ) (h : Opening.Decorated d L α) (v : Fringe s d α g)
    (w : Weld D) (j : Bool) (i : Fin (d+3)) (u : F)
    (gap : ¬ (Decor.graph d flip).Adj (.inr (w,j,i)) (.inl u)) :
    Disjoint (convexHull ℝ (extras s d α g w j i.val)) (convexHull ℝ (core r g u)) := by
  by_cases b : main flip w false = u
  · subst u
    have k : i.val+1 ≠ d+3 := fun e => gap (final_adj flip w j i e)
    rw [← v.fixed w j]
    exact row_gap m.rigid h (by omega) le_rfl
  exact v.apart w j i (by omega) u b

theorem distinct (m : Base r g σ) (h : Opening.Decorated d L α) (v : Fringe s d α g)
    (w z : Weld D) (j b : Bool) (i k : Fin (d+3))
    (ne : (w,j,i) ≠ (z,b,k))
    (gap : ¬ (Decor.graph d flip).Adj (.inr (w,j,i)) (.inr (z,b,k))) :
    Disjoint (convexHull ℝ (extras s d α g w j i.val))
      (convexHull ℝ (extras s d α g z b k.val)) := by
  by_cases e : w = z
  · subst z
    by_cases f : j = b
    · subst b
      have one : i.val+1 ≠ k.val := fun l => gap (near_adj flip w j i k l)
      have two : k.val+1 ≠ i.val := fun l => gap (by
        obtain ⟨e,g⟩ := near_adj flip w j k i l
        exact ⟨e,g.symm⟩)
      have diff : i ≠ k := fun l => ne (by rw [l])
      rcases lt_or_gt_of_ne diff with t|t
      · exact row_gap m.rigid h (by omega) (by omega)
      exact (row_gap m.rigid h (by omega) (by omega)).symm
    exact row_other m.rigid h (by omega) (by omega) f
  exact v.cross w z e j b i k (by omega) (by omega)

end VertexDecision.Universal.Imprint
