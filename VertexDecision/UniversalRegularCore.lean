import VertexDecision.UniversalRegularRim

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

variable {δ : ℝ} {a b c e : Option Bool} {x y z : V2}

abbrev hull (δ : ℝ) (a b c e : Mode) := convexHull ℝ (region δ a b c e)

theorem turn_hull (h : z ∈ hull δ b c e a) : turn z ∈ hull δ a b c e := by
  have cv : Convex ℝ (turn ⁻¹' hull δ a b c e) := by
    intro p hp q hq i j hi hj t
    rw [Set.mem_preimage,show turn (i • p + j • q) = i • turn p + j • turn q by
      ext <;> simp [turn,add_comm]]
    exact convex_convexHull ℝ _ hp hq hi hj t
  have u : region δ b c e a ⊆ turn ⁻¹' hull δ a b c e :=
    fun _ hz => subset_convexHull ℝ _ (rotate hz)
  exact (convexHull_min u cv : hull δ b c e a ⊆ turn ⁻¹' hull δ a b c e) h

theorem diamond {x y : ℝ} (hx : |x| ≤ 1/5) (hy : |y| ≤ 1/5) :
    (x,y) ∈ hull δ a b c e := by
  have cv : Convex ℝ (hull δ a b c e) := convex_convexHull ℝ _
  have bot := subset_convexHull ℝ _ (marked δ a b c e)
  have rt := subset_convexHull ℝ _ (rotate (marked δ b c e a))
  have top := subset_convexHull ℝ _ (rotate (rotate (marked δ c e a b)))
  have lt := subset_convexHull ℝ _ (rotate (rotate (rotate (marked δ e a b c))))
  obtain ⟨h,i⟩ := abs_le.mp hx
  obtain ⟨j,k⟩ := abs_le.mp hy
  have p : ((2*x,0):V2) ∈ hull δ a b c e := by
    convert cv rt lt (show 0 ≤ 1/2+8/7*x by linarith) (show 0 ≤ 1/2-8/7*x by linarith)
      (by ring) using 1
    ext <;> simp [turn,pin]; ring
  have q : ((0,2*y):V2) ∈ hull δ a b c e := by
    convert cv top bot (show 0 ≤ 1/2+8/7*y by linarith) (show 0 ≤ 1/2-8/7*y by linarith)
      (by ring) using 1
    ext <;> simp [turn,pin]; ring
  convert cv p q (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num) using 1
  ext <;> simp

theorem spine : ((0,-7/8+1/5):V2) ∈ hull δ a b c e := by
  have cv : Convex ℝ (hull δ a b c e) := convex_convexHull ℝ _
  convert cv (subset_convexHull ℝ _ (marked δ a b c e))
    (diamond (x:=0) (y:=0) (by norm_num) (by norm_num))
    (show (0:ℝ) ≤ 27/35 by norm_num) (show (0:ℝ) ≤ 8/35 by norm_num) (by norm_num) using 1
  ext <;> norm_num [pin]

theorem box (s : Small δ) (h : z ∈ region δ a b c e) : |z.1| ≤ 7/8 ∧ |z.2| ≤ 7/8 := by
  rcases mem.mp h with k|⟨p,k,rfl⟩|⟨p,k,rfl⟩|⟨p,k,rfl⟩
  all_goals
    obtain ⟨m,n,i,j⟩ := (strip s k).1
    simp only [turn,abs_le]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

end VertexDecision.Universal.Regular
