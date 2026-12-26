import VertexDecision.DiskNormalize

noncomputable section
namespace VertexDecision.DiskSection
open Flare Flare.Sections Separation DiskArms

def divider (k s : ℝ) : Form := ⟨k,1,-s,0⟩

variable {k q t s M : ℝ} {c : Chart} {v W : V3}

theorem divider_eval (p v : V3) (k s t : ℝ) :
    (divider k s).atPt (p + t • v) =
      (divider k s).atPt p + t*(k*v.1+v.2.1-s*v.2.2) := by
  simp only [divider,Form.atPt,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem speed_incline (l : 120*M*q*|k| ≤ 1) (p : 1 ≤ q) (safe : Speed M v)
    (h : 4*q*|v.2.1-s*v.2.2| ≤ v.2.2) :
    |k*v.1+v.2.1-s*v.2.2| ≤ 1/(3*q)*v.2.2 := by
  have z : 0 < q := by linarith
  have a := mul_le_mul_of_nonneg_left safe.long (show 0 ≤ q*|k| by positivity)
  have b := mul_le_mul_of_nonneg_left (abs_add_le (k*v.1) (v.2.1-s*v.2.2)) z.le
  rw [abs_mul,← add_sub_assoc] at b
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < 3*q)).mpr
  linarith only [h,a,b,l,(abs_le.mp safe.rise).1]

theorem Chart.Allowed.upper_bound (a : c.Allowed q t W) (tp : 0 < t) (ok : c.Valid q)
    (l : 120*c.M*q*|k| ≤ 1) (high : c.drift+1/(3*q) ≤ s) (x : V3)
    (h : x ∈ c.points t W) :
    ∃ i, (divider k s).atPt x ≤ (divider k s).atPt (c.anchor i) := by
  rcases a.rays tp ok x h with ⟨i,rfl⟩|⟨_,v,d,⟨i,rfl⟩,rfl,u,w,e⟩
  · exact ⟨i,le_rfl⟩
  have z := (abs_le.mp (speed_incline l ok.many w e)).2
  refine ⟨i,?_⟩
  rw [divider_eval]
  apply add_le_of_nonpos_right
  exact mul_nonpos_of_nonneg_of_nonpos u.le (by
    linarith only [z,mul_le_mul_of_nonneg_right high (w.lift c.big).1.le])

theorem Chart.Allowed.lower_bound (a : c.Allowed q t W) (tp : 0 < t) (ok : c.Valid q)
    (l : 120*c.M*q*|k| ≤ 1) (low : s ≤ c.drift-1/(3*q)) (x : V3)
    (h : x ∈ c.points t W) :
    ∃ i, (divider k s).atPt (c.anchor i) ≤ (divider k s).atPt x := by
  rcases a.rays tp ok x h with ⟨i,rfl⟩|⟨_,v,d,⟨i,rfl⟩,rfl,u,w,e⟩
  · exact ⟨i,le_rfl⟩
  have z := (abs_le.mp (speed_incline l ok.many w e)).1
  refine ⟨i,?_⟩
  rw [divider_eval]
  apply le_add_of_nonneg_right
  exact mul_nonneg u.le (by
    linarith only [z,mul_le_mul_of_nonneg_right low (w.lift c.big).1.le])

theorem compare_hulls {A B : Set V3} (l : Form)
    (strict : ∀ a ∈ A, ∀ b ∈ B, l.atPt a < l.atPt b)
    {x y : V3} (hx : Hull (· ∈ A) x) (hy : Hull (· ∈ B) y) :
    l.atPt x < l.atPt y := by
  induction hx with
  | @vertex a h =>
    induction hy with
    | vertex hb => exact strict _ h _ hb
    | between t ht top _ _ u v =>
      rw [affine]
      linarith only [mul_lt_mul_of_pos_left u (sub_pos.mpr top),mul_lt_mul_of_pos_left v ht]
  | between t ht top _ _ u v =>
    rw [affine]
    linarith only [mul_lt_mul_of_pos_left u (sub_pos.mpr top),mul_lt_mul_of_pos_left v ht]

end VertexDecision.DiskSection
