import VertexDecision.ReceiverTriangle

noncomputable section
namespace VertexDecision.Ten
open Flare Branches
open Narrow (Small)
open WeakPrecision (cos_le)

def localPoint (c s : ℝ) (z : V2) : V2 := (c*z.1+s*z.2,c*z.2-s*z.1)

theorem remote_box {L D c s : ℝ} {z : V2}
    (big : 10000 ≤ L) (ld : L ≤ D) (du : D ≤ 2*L)
    (coarse : 99/100 ≤ c) (unit : c^2+s^2 = 1) (angle : |L*s| ≤ 4)
    (dx : |z.1+D| ≤ 3) (dy : |z.2| ≤ 3) :
    |(localPoint c s z).1+D| ≤ 16 ∧ |(localPoint c s z).2| ≤ 16 := by
  have cp : 0 ≤ c := by linarith
  have uc : c ≤ 1 := by nlinarith only [unit,sq_nonneg s]
  have us : |s| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [unit,sq_nonneg c]
  have ro : 1-c ≤ |s| := by
    nlinarith only [unit,abs_nonneg s,sq_abs s,mul_nonneg cp (sub_nonneg.mpr uc)]
  have dp : 0 ≤ D := by linarith
  have ds : |D*s| ≤ 8 := by
    rw [abs_mul,abs_of_nonneg dp]
    rw [abs_mul,abs_of_pos (show 0 < L by linarith)] at angle
    linarith only [angle,mul_le_mul_of_nonneg_right du (abs_nonneg s)]
  have dc : |D*(1-c)| ≤ 8 := by
    rw [abs_mul,abs_of_nonneg dp] at ds ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr uc)]
    exact (mul_le_mul_of_nonneg_left ro dp).trans ds
  have lim (x a : ℝ) (u : |x| ≤ 1) (v : |a| ≤ 3) : |x*a| ≤ 3 := by
    rw [abs_mul]; exact (mul_le_mul u v (abs_nonneg a) zero_le_one).trans (by norm_num)
  have ac : |c| ≤ 1 := by rwa [abs_of_nonneg cp]
  have e := abs_le.mp (lim c _ ac dx)
  have f := abs_le.mp (lim c _ ac dy)
  have g := abs_le.mp (lim s _ us dx)
  have h := abs_le.mp (lim s _ us dy)
  rw [abs_le] at ds dc
  simp only [localPoint,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [ds,dc,e,f,g,h]

theorem corner_box {D u h r : ℝ} {a : Turn} (ha : Small a)
    (pr : 0 < r) (ur : r ≤ 1/20000) (lt : 0 ≤ u) (ut : u ≤ 1/100)
    (lo : 1/2 ≤ D*u+h) (hi : D*u+h ≤ 2) :
    |(corner D u h r a).1+D| ≤ 3 ∧ |(corner D u h r a).2| ≤ 3 := by
  have ca : 0 ≤ a.c := by linarith only [ha.1]
  have p := mul_le_mul ur (cos_le a) ca (by norm_num)
  have q := mul_le_mul ur ha.2.2 ha.2.1 (by norm_num)
  simp only [corner,Turn.act,Prod.fst_add,Prod.snd_add,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;>
    linarith only [ha.1,ha.2.1,ha.2.2,cos_le a,lo,hi,lt,ut,p,q,pr,ur,
      mul_nonneg pr.le ca,mul_nonneg pr.le ha.2.1]

theorem corner_level {L D u h r e c s : ℝ} {a : Turn} (ha : Small a)
    (big : 10000 ≤ L) (ld : L ≤ D) (du : D ≤ 2*L)
    (pr : 0 < r) (ur : r ≤ 1/20000) (lt : 0 ≤ u) (ut : u ≤ 1/100)
    (lo : 1/2 ≤ D*u+h) (hi : D*u+h ≤ 2) (eo : -1 ≤ e) (ep : e ≤ 0)
    (coarse : 99/100 ≤ c) (unit : c^2+s^2 = 1) (angle : |L*s| ≤ 4)
    (sep : Outside L D u e (localPoint c s (corner D u h r a))) :
    level D u h e r a c s ≤ 0 := by
  obtain ⟨dx,dy⟩ := corner_box ha pr ur lt ut lo hi
  obtain ⟨p,q⟩ := remote_box big ld du coarse unit angle dx dy
  have x := (abs_le.mp p).2
  have y := (abs_le.mp q).2
  have test := sep.low big ld du ep p
    (by linarith only [y,eo,mul_nonpos_of_nonneg_of_nonpos lt (show
      (localPoint c s (corner D u h r a)).1 ≤ 0 by linarith only [x,ld,big])])
  simp only [localPoint] at test
  unfold level
  dsimp only
  linarith only [test]

end VertexDecision.Ten
