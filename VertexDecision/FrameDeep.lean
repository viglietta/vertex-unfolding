import VertexDecision.FrameGuard
import VertexDecision.RimBank
noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Separation Slice Filter _root_.Topology
open scoped Classical

variable {I : Type} {v : I → V3} {P Q : Set I} {s t : Set V3}

def Deep (v : I → V3) (P : Set I) (x : V3) :=
  xy x ∈ convexHull ℝ (flatPlan v '' P) ∧ Inner v P x

theorem Pattern.deep (p : Pattern) (v : I → V3) (i j k : I) (z : ℝ) :
    Deep v {i,j,k} (p.apex (v i) (v j) (v k) z) := by
  let x := mix (mix (v i) (v j) p.side.val) (v k) p.toward.val
  have eq : xy (p.apex (v i) (v j) (v k) z) = xy x := rfl
  let P : Set I := {i,j,k}
  let S := convexHull ℝ (flatPlan v '' P)
  have cv : Convex ℝ S := convex_convexHull _ _
  have mem (a : I) (h : a ∈ P) : xy (v a) ∈ S := subset_convexHull _ _ ⟨a,h,rfl⟩
  have f : xy (mix (v i) (v j) p.side.val) ∈ S := cv (mem i (by simp [P]))
    (mem j (by simp [P])) p.side.rest.le p.side.lo.le (by ring)
  refine ⟨cv f (mem k (by simp [P])) p.toward.rest.le p.toward.lo.le (by ring),?_⟩
  rintro l pl nn ⟨a,m,pos⟩
  rw [← lifted_xy pl,eq,lifted_xy pl]
  unfold x
  rw [mix_eval,mix_eval]
  have u := mul_nonneg p.side.rest.le (nn i (by simp))
  have w := mul_nonneg p.side.lo.le (nn j (by simp))
  have b := mul_nonneg p.toward.lo.le (nn k (by simp))
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
  rcases m with rfl|rfl|rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos p.toward.rest
      (add_pos_of_pos_of_nonneg (mul_pos p.side.rest pos) w)) b
  · exact add_pos_of_pos_of_nonneg (mul_pos p.toward.rest
      (add_pos_of_nonneg_of_pos u (mul_pos p.side.lo pos))) b
  exact add_pos_of_nonneg_of_pos (mul_nonneg p.toward.rest.le (add_nonneg u w)) (mul_pos p.toward.lo pos)

theorem Deep.step {x y : V3} (a : Deep v P x)
    (b : xy y ∈ convexHull ℝ (flatPlan v '' P)) {d : ℝ} (lo : 0 ≤ d) (hi : d < 1) :
    Deep v P (mix x y d) := by
  refine ⟨convex_convexHull ℝ _ a.1 b (sub_nonneg.mpr hi.le) lo (by ring),?_⟩
  intro l pl nn pos
  have lr : 0 ≤ lifted l (xy y) := by
    apply (Slice.high _ (lifted_flat l) _ Set.univ _ b).1
    rintro _ ⟨i,m,rfl⟩
    refine ⟨?_,fun _ => Set.mem_univ _⟩
    rw [flatPlan,lifted_xy pl]
    exact nn i m
  rw [lifted_xy pl] at lr
  rw [mix_eval]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hi) (a.2 l pl nn pos)) (mul_nonneg lo lr)

theorem Blueprint.deep_rim {f : Blueprint} {r : Rates} {d : ℝ}
    (a : f.A ∈ v '' P) (b : f.B ∈ v '' P) (c : f.C ∈ v '' P)
    (deep : Deep v P f.D) (short : Frame.Short r d)
    (m : Row) (i : Fin 3) : Deep v P (f.rim r d 0 m i) := by
  let S := convexHull ℝ (flatPlan v '' P)
  have mem {x} (h : x ∈ v '' P) : xy x ∈ S := by
    obtain ⟨j,e,rfl⟩ := h
    exact subset_convexHull _ _ ⟨j,e,rfl⟩
  have strong (j : Row) : Deep v P (f.raw 0 (.inr j)) := by
    have u : Deep v P f.U := deep.step (mem a) f.cuts.u.lo.le f.cuts.u.hi
    have n : Deep v P f.V := deep.step (mem b) f.cuts.v.lo.le f.cuts.v.hi
    have w : Deep v P (f.W 0) := by
      apply deep.step (mem c)
      · unfold wDepth; split; exact le_rfl; exact f.cuts.w.lo.le
      unfold wDepth; split; exact zero_lt_one; exact f.cuts.w.hi
    have z : Deep v P (f.Z 0) := by
      apply w.step (mem c)
      · unfold zDepth; split; exact le_rfl; exact f.cuts.z.lo.le
      unfold zDepth; split; exact zero_lt_one; exact f.cuts.z.hi
    rcases (by decide : ∀ j : Row, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4) j with rfl|rfl|rfl|rfl|rfl
    · exact w.step u.1 f.cuts.x.lo.le f.cuts.x.hi
    · exact u
    · exact z
    · exact n
    exact w.step n.1 f.cuts.y.lo.le f.cuts.y.hi
  have weak (k : Knot) : xy (f.raw 0 k) ∈ S := by
    rcases k with j|j
    · rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
      · exact mem a
      · exact mem b
      exact mem c
    exact (strong j).1
  unfold rim tip
  apply (strong m).step (weak _)
  · unfold clipRate; split; simp; exact (short m i).1.le
  unfold clipRate; split; simp; exact (short m i).2

end VertexDecision.Cap.Patch
