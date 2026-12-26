import VertexDecision.DiskData
import VertexDecision.DiskTree

noncomputable section
namespace VertexDecision.DiskSection.Chart
open Flare Flare.Sections DiskArms Branches

variable (c : Chart) {q t T : ℝ}

def tipDrift (q : ℝ) (j : Fin 29) := c.drift+j.val/(200*q)

def candidate (q T : ℝ) (j : Fin 29) := c.world 0 (c.tipDrift q j*T) T

theorem candidate_level (q T : ℝ) (j : Fin 29) : c.level.atPt (c.candidate q T j) = T :=
  c.world_level _ _ _

theorem plane_diff (t T a b : ℝ) (i : Index) :
    (c.panelPlane t i).atPt (c.world 0 a T) -
      (c.panelPlane t i).atPt (c.world 0 b T) =
      ((c.point t (next i)).1-(c.point t i).1)*(a-b) := by
  simp only [panelPlane,tiltForm,combine_eval,world_level]
  generalize (through (c.point t i) (c.point t (next i))).atPt (c.foot i) /
    (t-c.level.atPt (c.foot i)) = u
  simp [through,Form.atPt,world]
  ring

theorem grid_avoids (tp : 0 < t) (tall : t < T) (qp : 0 < q) :
    ∃ j, c.Avoids t (c.candidate q T j) := by
  by_contra bad
  have choose (j : Fin 29) : ∃ i, (c.panelPlane t i).atPt (c.candidate q T j) = 0 := by
    by_contra! e
    exact bad ⟨j,e⟩
  choose f blocked using choose
  have inj : Function.Injective f := by
    intro j k e
    have a := blocked j
    rw [e] at a
    have u := c.plane_diff t T (c.tipDrift q j*T) (c.tipDrift q k*T) (f k)
    unfold candidate at a
    have b := blocked k
    unfold candidate at b
    rw [a,b,sub_self] at u
    have y := sub_eq_zero.mp ((mul_eq_zero.mp u.symm).resolve_left
      (sub_ne_zero.mpr (c.horizontal tp (f k)).symm))
    have drift := mul_right_cancel₀ (tp.trans tall).ne' y
    unfold tipDrift at drift
    have eq := (div_left_inj₀ (show 200*q ≠ 0 by positivity)).mp (add_left_cancel drift)
    exact Fin.ext (Nat.cast_injective eq)
  have no := Fintype.card_le_of_injective f inj
  simp [Index] at no

variable {c}

theorem Valid.tip_drift (ok : c.Valid q) (j : Fin 29) :
    Drift c.M q c.drift 0 (c.tipDrift q j) := by
  have qp : 0 < q := by linarith only [ok.many]
  have p : 0 ≤ (j.val:ℝ)/(200*q) := by positivity
  have b : (j.val:ℝ) ≤ 28 := by exact_mod_cast (show j.val ≤ 28 by omega)
  have m : (j.val:ℝ)/(200*q) ≤ 1/5 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [ok.many,b])
  refine ⟨by rw [abs_zero]; linarith only [c.big],?_,by linarith only [ok.central],?_⟩
  · apply (abs_add_le _ _).trans
    rw [abs_of_nonneg p]
    linarith only [ok.central,m]
  · rw [tipDrift,add_sub_cancel_left,abs_of_nonneg p]
    have e := mul_div_cancel₀ (j.val:ℝ) (show 200*q ≠ 0 by positivity)
    linarith only [e,b]

theorem Valid.tip_rate (ok : c.Valid q) (j : Fin 29) :
    Speed c.M (velocity c.g 0 (c.tipDrift q j)) :=
  drift_speed c.big ok.many ok.shear (ok.tip_drift j)

theorem Valid.tip_interval (ok : c.Valid q) (j : Fin 29) :
    4*q*|c.tipDrift q j-c.drift*(velocity c.g 0 (c.tipDrift q j)).2.2| ≤
      (velocity c.g 0 (c.tipDrift q j)).2.2 :=
  corrected_interval c.big ok.many ok.shear (ok.tip_drift j)

theorem candidate_ray (c : Chart) (q T : ℝ) (j : Fin 29) :
    c.candidate q T j = c.O + T • velocity c.g 0 (c.tipDrift q j) := by
  apply Prod.ext
  · simp [candidate,world,velocity]
  apply Prod.ext <;> simp [candidate,world,velocity] <;> ring

theorem Valid.tall (ok : c.Valid q) (p : 0 < T) (j : Fin 29) :
    Tall c.O (c.candidate q T j) T := by
  have v := ok.tip_drift j
  have e := rise_bound c.big ok.many ok.shear v
  let z := (velocity c.g 0 (c.tipDrift q j)).2.2
  have small : |z-1| ≤ 1/10 := by
    change 1000*q*|z-1| ≤ 6 at e
    linarith only [e,mul_le_mul_of_nonneg_right ok.many (abs_nonneg (z-1))]
  rw [candidate_ray]
  constructor
  · change 9*T ≤ 10*(c.O.2.2+T*z-c.O.2.2)
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp small).1 p.le]
  · simpa [velocity] using p.le
  · change |c.O.2.1+T*c.tipDrift q j-c.O.2.1| ≤ 2*T
    rw [add_sub_cancel_left,abs_mul,abs_of_pos p]
    linarith only [mul_le_mul_of_nonneg_left v.cross p.le,p]

def Allowed (c : Chart) (q t : ℝ) (W : V3) :=
  ∃ T, t < T ∧ ∃ j, W = c.candidate q T j ∧ c.Avoids t W

def choices (ok : c.Valid q) (tp : 0 < t) : TipChoice where
  O := c.O
  allowed := c.Allowed q t
  high := by
    intro m
    let T := max m (t+1)
    have hi : t < T := (lt_add_one t).trans_le (le_max_right _ _)
    have qp : 0 < q := by linarith only [ok.many]
    obtain ⟨j,good⟩ := c.grid_avoids tp hi qp
    exact ⟨T,le_max_left _ _,_,ok.tall (tp.trans hi) j,T,hi,j,rfl,good⟩

theorem Allowed.geometry {W : V3} (h : c.Allowed q t W) (tp : 0 < t) :
    c.Geometry t W := by
  obtain ⟨T,hi,j,rfl,good⟩ := h
  exact c.geometry tp ((c.candidate_level q T j).symm ▸ hi) good

end VertexDecision.DiskSection.Chart
