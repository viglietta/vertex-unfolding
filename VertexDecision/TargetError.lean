import VertexDecision.DirectionCost

noncomputable section
namespace VertexDecision.Jet
open Flare Plane Cap Cap.Pins Cap.Plates Cap.WallLine

def Limit (n : ℕ) (x : ℝ) := |x| ≤ 2^n

variable {n m : ℕ} {x y t : ℝ}

theorem Limit.rat (a : SmallRat n x) : Limit n x := a.le

theorem Limit.mono (a : Limit n x) (p : n ≤ m) : Limit m x :=
  le_trans a (pow_le_pow_right₀ (by norm_num) p)

theorem Limit.mul (a : Limit n x) (b : Limit m y) : Limit (n+m) (x*y) := by
  unfold Limit at *
  rw [abs_mul,pow_add]
  exact mul_le_mul a b (abs_nonneg _) (by positivity)

theorem Limit.sub (a : Limit n x) (b : Limit n y) : Limit (n+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact abs_add_pow a (by rw [abs_neg];exact b)

theorem Limit.close (a : Limit n x) (s : |y| ≤ t^3) : Close n t (x*y) 0 := by
  unfold Close
  rw [sub_zero,abs_mul]
  exact mul_le_mul a s (abs_nonneg _) (by positivity)

theorem Limit.near (a : Limit n x) (p : 0 < t) (s : t ≤ 1)
    (d : |y-x| ≤ t^3) : Limit (n+1) y := by
  rw [← sub_add_cancel y x]
  exact abs_add_pow (d.trans ((pow_le_one₀ p.le s).trans (one_le_pow₀ (by norm_num)))) a

def defect (n : ℕ) := 8*(n+1)

theorem raise_deviation {a b : V2} {u v H : ℝ}
    (l : SmallRat2 n a) (r : SmallRat2 n b) (p : SmallRat n u) (q : SmallRat n v) (z : SmallRat n H)
    (lim : Limit (n+2) y) (pos : 0 < t) (err : |y-x| ≤ t^3) :
    Close (defect n) t (raise a b u v (t^3) y H).2 (raise a b u v 0 x H).2 := by
  have dx := r.1.sub l.1
  have dy := r.2.sub l.2
  have phase : Limit (3*n+4) (phase a b y) := by
    rw [WallLine.phase,div_eq_mul_inv]
    exact ((lim.sub ((Limit.rat l.1).mono (by omega))).mul (Limit.rat dx.inv)).mono (by omega)
  have residual : Limit (5*n+6) (H-blend u v (WallLine.phase a b y)) := by
    rw [WallLine.blend,← sub_sub]
    have step := phase.mul (Limit.rat (q.sub p))
    exact (((Limit.rat (z.sub p)).mono (by omega)).sub step).mono (by omega)
  have a₁ := ((Limit.rat (dy.div dx)).close err).mono pos (show _ ≤ 7*n+7 by omega)
  have a₂ := (((Limit.rat dx).mul residual).close (show |t^3| ≤ t^3 by
    rw [abs_of_pos (by positivity)])).mono pos (show _ ≤ 7*n+7 by omega)
  have j := a₁.add a₂.neg
  unfold Close at j ⊢
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (show 7*n+7+1 ≤ defect n by unfold defect;omega)) (by positivity))
  apply le_trans _ j
  apply le_of_eq
  congr 1
  simp [raise,blend,WallLine.phase,div_eq_mul_inv]
  ring

def Near (t : ℝ) (x y : V2) := |y.1-x.1| ≤ t^3 ∧ |y.2-x.2| ≤ t^3

variable {U K R : Type} {A : Pins U K R} {X : A.Bottom → V2}
variable {pos : A.Bottom → V3} {H : ℝ} {P : Belt R → V2}
variable (q : ∀ b, SmallRat2 n (X b)) (g : A.Drawing X)
variable (p : 0 < t) (s : t ≤ 1)
include q g p s

theorem low_lim (v : Belt R) :
    Limit (n+1) (A.lowAt X t v).1 ∧ Limit (n+1) (A.lowAt X t v).2 := by
  have z := g.on_circle v
  unfold sq2 dot2 at z
  have u : |(A.ray X v).1| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (A.ray X v).2],by nlinarith [sq_nonneg (A.ray X v).2]⟩
  have w : |(A.ray X v).2| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (A.ray X v).1],by nlinarith [sq_nonneg (A.ray X v).1]⟩
  have step (x : ℝ) (h : |x| ≤ 1) : |t*x| ≤ 2^n := by
    rw [abs_mul,abs_of_pos p]
    exact (mul_le_of_le_one_left (abs_nonneg _) s).trans (h.trans (one_le_pow₀ (by norm_num)))
  exact ⟨abs_add_pow (q _).1.le (step _ u),abs_add_pow (q _).2.le (step _ w)⟩

theorem target_ray (z : ∀ b, SmallRat3 n (pos b)) (h : SmallRat n H) (m : A.SpanX X)
    (a : ∀ v, Near t (A.lowAt X t v) (P v)) (v : Belt R) :
    Ray n tipIndex (defect n) t (fun u => A.lowAt X u v) (A.pick X pos H (t^3) P v) := by
  have root := root_direction q v
  have base := q (A.plates.ground v)
  have lift {x y} (l : |x-y| ≤ t^3) : Close (defect n) t x y :=
    l.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  refine ⟨⟨⟨_,_,base.1.toRoot.mono le_rfl tip_pos,root.1,fun _ => rfl⟩,?_⟩,
    ⟨⟨_,_,base.2.toRoot.mono le_rfl tip_pos,root.2,fun _ => rfl⟩,?_⟩⟩
  · rw [pick_first]
    exact lift (a v).1
  unfold pick
  split
  next e =>
    let i := A.point v.1
    let j := A.point (A.along v.1)
    have b := ((low_lim q g p s v).1).near p s (a v).1
    have h' := raise_deviation (q i) (q j) (z i).2.2 (z j).2.2 h b p (a v).1
    have eq : raise (X i) (X j) (pos i).2.2 (pos j).2.2 0 (A.lowAt X t v).1 H =
        A.lowAt X t v := fixed_pick m t v e _ _ _
    rw [eq] at h'
    exact h'
  exact lift (a v).2

end VertexDecision.Jet
