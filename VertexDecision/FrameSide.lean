import VertexDecision.FrameCorner
import VertexDecision.BlockFans

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Separation Slice Filter _root_.Topology
open scoped Classical

variable {I : Type} {v : I → V3} {P Q : Set I} {s t : Set V3}
open Cell

theorem same_half {a b c w : V2} {S : Set V2} (cv : Convex ℝ S)
    (ha : a ∈ S) (hb : b ∈ S) (hw : w ∈ S)
    (ac : 0 < Cell.turn a b c) (aw : 0 < Cell.turn a b w) :
    ∃ x ∈ S, x ∈ convexHull ℝ ({a,b,c} : Set V2) ∧ Cell.turn a b x ≠ 0 := by
  let p : V2 := (1/2 : ℝ) • a + (1/2 : ℝ) • b
  let m (d : ℝ) := (1-d) • p + d • w
  have hp : p ∈ S := cv ha hb (by norm_num) (by norm_num) (by norm_num)
  have mid (u v) : Cell.turn u v (m 0) = (1/2)*Cell.turn u v a + (1/2)*Cell.turn u v b := by
    have e : m 0 = p := by simp [m]
    rw [e]
    exact Slice.through u v a b _ _ (by norm_num)
  have first : 0 < Cell.turn b c (m 0) := by
    rw [mid,← Cell.rotate a b c,Slice.start]
    linarith
  have sec : 0 < Cell.turn c a (m 0) := by
    rw [mid,Slice.finish,Cell.rotate c a b]
    linarith
  have u : Continuous (fun d => Cell.turn b c (m d)) := by unfold m Cell.turn Plane.det; fun_prop
  have v : Continuous (fun d => Cell.turn c a (m d)) := by unfold m Cell.turn Plane.det; fun_prop
  have h : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < 1 ∧ 0 < Cell.turn b c (m d) ∧ 0 < Cell.turn c a (m d) :=
    eventually_mem_nhdsWithin.and (((gt_mem_nhds zero_lt_one).and
      ((Cell.keep_pos u first).and (Cell.keep_pos v sec))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨d,hd,h1,hl,hr⟩ := h.exists
  have top : 0 < Cell.turn a b (m d) := by
    change 0 < Cell.turn a b ((1-d) • p + d • w)
    rw [Slice.through _ _ _ _ _ _ (by ring)]
    have e : Cell.turn a b p = 0 := by
      unfold p
      rw [Slice.through _ _ _ _ _ _ (by norm_num),Slice.start,Slice.finish]
      ring
    rw [e,mul_zero,zero_add]
    exact mul_pos hd aw
  have fan : Fan (m d) a b c := by
    unfold Fan
    rw [Cell.rotate (m d) a b,Cell.rotate (m d) b c,Cell.rotate (m d) c a]
    exact ⟨top,hl,hr⟩
  exact ⟨_,cv hp hw (sub_nonneg.mpr h1.le) hd.le (by ring),_root_.interior_subset fan.interior,top.ne'⟩

theorem different_halves {a b c w : V2} {S : Set V2} (cv : Convex ℝ S)
    (ha : a ∈ S) (hb : b ∈ S) (hw : w ∈ S)
    (ac : Cell.turn a b c ≠ 0) (aw : Cell.turn a b w ≠ 0)
    (line : ∀ x ∈ S, x ∈ convexHull ℝ ({a,b,c} : Set V2) → Cell.turn a b x = 0) :
    Cell.turn a b c * Cell.turn a b w < 0 := by
  have rev (z) : Cell.turn b a z = -Cell.turn a b z := by
    rw [← Cell.rotate z b a,Slice.reverse,Cell.rotate]
  rcases lt_or_gt_of_ne ac with l|l <;> rcases lt_or_gt_of_ne aw with k|k
  · obtain ⟨x,u,h,e⟩ := same_half cv hb ha hw (c := c)
      (by rw [rev]; exact neg_pos.mpr l) (by rw [rev]; exact neg_pos.mpr k)
    rw [Set.insert_comm] at h
    exact (e (by rw [rev,line _ u h,neg_zero])).elim
  · exact mul_neg_of_neg_of_pos l k
  · exact mul_neg_of_pos_of_neg l k
  · obtain ⟨x,u,h,e⟩ := same_half cv ha hb hw l k
    exact (e (line _ u h)).elim

end VertexDecision.Cap.Patch
