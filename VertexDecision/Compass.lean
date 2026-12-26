import VertexDecision.Cell

noncomputable section
namespace VertexDecision.Compass
open Flare Plane Cell

variable {a b c d n : V2}

def unit (x : V2) : V2 := (Real.sqrt (sq2 x))⁻¹ • x

theorem pos (h : a ≠ 0) : 0 < sq2 a := by
  by_contra! k
  unfold sq2 dot2 at k
  have x : a.1 = 0 := by nlinarith [sq_nonneg a.2]
  have y : a.2 = 0 := by nlinarith [sq_nonneg a.1]
  exact h (Prod.ext x y)

theorem normalized (h : a ≠ 0) : sq2 (unit a) = 1 := by
  have s := pos h
  have eq : sq2 (unit a) = (Real.sqrt (sq2 a))⁻¹ ^ 2 * sq2 a := by
    simp [unit,sq2,dot2]
    ring
  rw [eq,inv_pow,Real.sq_sqrt s.le,inv_mul_cancel₀ s.ne']

theorem antipode (a b : V2) : det b a = -det a b := by
  unfold det
  ring

theorem cycle (a b c : V2) : turn a b c = det a b + det b c - det a c := by
  simp [turn,det]
  ring

theorem chord_sq (ha : sq2 a = 1) (hb : sq2 b = 1) :
    sq2 (a-b) = 2 * (1-dot2 a b) := by
  have e : sq2 (a-b) = sq2 a + sq2 b - 2 * dot2 a b := by
    simp [sq2,dot2]
    ring
  rw [e,ha,hb]
  ring

theorem inner (ha : sq2 a = 1) (hb : sq2 b = 1) (ne : a ≠ b) :
    0 < 1 - dot2 a b := by
  have h := pos (sub_ne_zero.mpr ne)
  rw [chord_sq ha hb] at h
  linarith

theorem over (ha : sq2 a = 1) (hb : sq2 b = 1) (ne : a ≠ b) :
    det a b < Real.sqrt (sq2 (a-b)) := by
  have e : dot2 a b ^ 2 + det a b ^ 2 = sq2 a * sq2 b := by
    unfold sq2 det dot2
    ring
  have p := pos (sub_ne_zero.mpr ne)
  have h := inner ha hb ne
  have q := Real.sqrt_pos.mpr p
  rw [ha,hb] at e
  have g := Real.sq_sqrt p.le
  by_contra! m
  nlinarith only [chord_sq ha hb,sq_pos_of_pos h,e,g,pow_le_pow_left₀ q.le m 2]

def mid (a b : V2) : V2 :=
  unit (-(a-b).2,(a-b).1)

theorem arc (ha : sq2 a = 1) (hb : sq2 b = 1) (ne : a ≠ b) :
    sq2 (mid a b) = 1 ∧ 0 < turn a (mid a b) b ∧
      0 < det a (mid a b) ∧ 0 < det (mid a b) b := by
  let w : V2 := (-(a-b).2,(a-b).1)
  have e : sq2 w = sq2 (a-b) := by simp [w,sq2,dot2]; ring
  have h := pos (sub_ne_zero.mpr ne)
  have p : 0 < sq2 w := e.symm ▸ h
  have wn : w ≠ 0 := fun eq => by simp [eq,sq2,dot2] at p
  have s := Real.sqrt_pos.mpr h
  have da : det a w = 1 - dot2 a b := by
    rw [← ha]
    simp [det,w,sq2,dot2]
    ring
  have db : det w b = 1 - dot2 a b := by
    rw [← hb]
    simp [det,w,sq2,dot2]
    ring
  have u : det a (unit w) = (Real.sqrt (sq2 (a-b)))⁻¹ * (1-dot2 a b) := by
    rw [← da,← e]
    simp [det,unit]
    ring
  have v : det (unit w) b = (Real.sqrt (sq2 (a-b)))⁻¹ * (1-dot2 a b) := by
    rw [← db,← e]
    simp [det,unit]
    ring
  change sq2 (unit w) = 1 ∧ 0 < turn a (unit w) b ∧ 0 < det a (unit w) ∧ 0 < det (unit w) b
  rw [cycle,u,v]
  have good := mul_pos (inv_pos.mpr s) (inner ha hb ne)
  refine ⟨normalized wn,?_,good,good⟩
  have eq : (Real.sqrt (sq2 (a-b)))⁻¹ * (1-dot2 a b) +
      (Real.sqrt (sq2 (a-b)))⁻¹ * (1-dot2 a b) = Real.sqrt (sq2 (a-b)) := by
    rw [← mul_add,← two_mul,← chord_sq ha hb]
    have q := Real.sq_sqrt h.le
    field_simp
    linarith
  rw [eq]
  exact sub_pos.mpr (over ha hb ne)

def slope (a b : V2) := det a b / (1 - dot2 a b)

theorem left_ne (h : 0 < turn a b c) : a ≠ b := by
  rintro rfl
  simp [turn,det] at h

theorem right_ne (h : 0 < turn a b c) : a ≠ c := by
  rintro rfl
  simp [turn,det] at h

theorem slope_iff (ha : sq2 a = 1) (hb : sq2 b = 1) (hc : sq2 c = 1)
    (ab : a ≠ b) (ac : a ≠ c) :
    0 < turn a b c ↔ slope a c < slope a b := by
  have id : det a b * dot2 a c - det a c * dot2 a b = -sq2 a * det b c := by
    unfold sq2 det dot2
    ring
  rw [ha] at id
  rw [cycle,slope,slope,div_lt_div_iff₀ (inner ha hc ac) (inner ha hb ab)]
  constructor <;> intro h <;> linarith

theorem transit (ha : sq2 a = 1) (hb : sq2 b = 1) (hc : sq2 c = 1) (hd : sq2 d = 1)
    (x : 0 < turn a b c) (y : 0 < turn a c d) :
    0 < turn a b d ∧ 0 < turn b c d := by
  have first {a b c d : V2} (ha : sq2 a = 1) (hb : sq2 b = 1)
      (hc : sq2 c = 1) (hd : sq2 d = 1) (s : 0 < turn a b c) (t : 0 < turn a c d) :
      0 < turn a b d :=
    (slope_iff ha hb hd (left_ne s) (right_ne t)).mpr
      (((slope_iff ha hc hd (left_ne t) (right_ne t)).mp t).trans
      ((slope_iff ha hb hc (left_ne s) (right_ne s)).mp s))
  refine ⟨first ha hb hc hd x y,?_⟩
  rw [Cell.rotate]
  exact first hc hd ha hb (by rwa [← Cell.rotate]) (by rwa [Cell.rotate])

theorem shield (ha : sq2 a = 1) (hb : sq2 b = 1) (hc : sq2 c = 1)
    (p : 0 < det a b) (u : 0 < dot2 n a) (v : 0 < dot2 n b) (w : dot2 n c < 0) :
    0 < turn a b c := by
  have identity : dot2 n c * det a b = dot2 n a * det c b + dot2 n b * det a c := by
    unfold det dot2
    ring
  by_cases q : det a c ≤ 0
  · have ac : a ≠ c := by rintro rfl; exact (lt_asymm u w)
    have ab : a ≠ b := by rintro rfl; simp [det,mul_comm] at p
    rw [slope_iff ha hb hc ab ac]
    exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg q (inner ha hc ac).le)
      (div_pos p (inner ha hb ab))
  · have cb : det c b < 0 := by
      by_contra! k
      have i := mul_nonneg u.le k
      have j := mul_nonneg v.le (le_of_not_ge q)
      linarith only [identity,i,j,mul_neg_of_neg_of_pos w p]
    have bc : b ≠ c := by rintro rfl; exact (lt_asymm v w)
    have ba : b ≠ a := by rintro rfl; simp [det,mul_comm] at p
    rw [Cell.rotate,slope_iff hb hc ha bc ba]
    have bp : det b a < 0 := by rw [antipode]; exact neg_lt_zero.mpr p
    have cp : 0 < det b c := by rw [antipode]; exact neg_pos.mpr cb
    exact lt_trans (div_neg_of_neg_of_pos bp (inner hb ha ba))
      (div_pos cp (inner hb hc bc))

end VertexDecision.Compass
