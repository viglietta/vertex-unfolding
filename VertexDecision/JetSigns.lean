import VertexDecision.SmallRoot

noncomputable section
namespace VertexDecision.Jet
open SmallRoot

def Close (e : ℕ) (t x y : ℝ) : Prop := |x-y| ≤ 2^e*t^3

variable {n k l e d : ℕ} {x y a b c t u : ℝ}

theorem Close.refl (p : 0 < t) (x : ℝ) : Close e t x x := by
  unfold Close
  rw [sub_self,abs_zero]
  positivity

theorem Close.mono (h : Close e t x y) (p : 0 < t) (m : e ≤ d) : Close d t x y :=
  le_trans h (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) m) (by positivity))

theorem Close.neg (h : Close e t x y) : Close e t (-x) (-y) := by
  unfold Close
  rw [neg_sub_neg,abs_sub_comm]
  exact h

theorem Close.add (h : Close e t x a) (g : Close e t y b) :
    Close (e+1) t (x+y) (a+b) := by
  unfold Close at *
  rw [show x+y-(a+b) = x-a+(y-b) by ring,pow_succ]
  exact (abs_add_le _ _).trans (by linarith)

theorem Close.scale (h : Close e t x y) (lim : |a| ≤ 2^d) :
    Close (d+e) t (a*x) (a*y) := by
  unfold Close at *
  rw [← mul_sub,abs_mul,pow_add,mul_assoc]
  exact mul_le_mul lim h (abs_nonneg _) (by positivity)

theorem abs_add_pow (h : |x| ≤ 2^e) (g : |y| ≤ 2^e) : |x+y| ≤ 2^(e+1) := by
  rw [pow_succ]; exact (abs_add_le _ _).trans (by linarith)

theorem Close.bound (h : Close e t x a) (g : |a| ≤ 2^d) (s : t ≤ 1) :
    |x| ≤ 2^(d+e+1) := by
  rw [← sub_add_cancel x a]
  apply abs_add_pow
  · apply le_trans h
    exact (mul_le_of_le_one_right (by positivity)
      (show t^3 ≤ 1 by simpa using (Odd.strictMono_pow (by decide : Odd 3)).monotone s)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  exact g.trans (pow_le_pow_right₀ (by norm_num) (by omega))

def sharp (n k e : ℕ) := budget n k + budget n k + e + 4

structure Early (n k e : ℕ) (t : ℝ) : Prop where
  pos : 0 < t
  tiny : t ≤ (2^(sharp n k e) : ℝ)⁻¹

theorem Early.mono (h : Early n k e t) (m : l ≤ k) (v : d ≤ e) : Early n l d t := by
  have a : budget n l ≤ budget n k := by
    unfold budget PowerSpan.radius
    have j := Nat.mul_le_mul (Nat.mul_le_mul_right (n+1) m) (show 2*l+1 ≤ 2*k+1 by omega)
    omega
  exact ⟨h.pos,h.tiny.trans (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by unfold sharp;omega)))⟩

theorem Early.small (h : Early n k e t) : t ≤ 1 :=
  h.tiny.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

theorem Early.cut (h : Early n k e t) (q : 0 < u) (j : u ≤ t) : Early n k e u :=
  ⟨q,j.trans h.tiny⟩

theorem Early.lean (h : Early n k e t) (v : SmallRoot n k a) (w : a ≠ 0) :
    (2*2^(budget n k) + 2^e : ℝ)*t < |a| := by
  let B := (2:ℝ)^budget n k
  let E := (2:ℝ)^e
  have p : 1 ≤ B := one_le_pow₀ (by norm_num)
  have s : 1 ≤ E := one_le_pow₀ (by norm_num)
  have G : 0 < B := zero_lt_one.trans_le p
  apply lt_of_lt_of_le _ (v.gap w)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.tiny (by positivity))
  rw [sharp,pow_add,pow_add,pow_add]
  change (2*B+E)*(B*B*E*2^4)⁻¹ < B⁻¹
  have ep : 0 < E := zero_lt_one.trans_le s
  field_simp
  nlinarith only [p,s,mul_pos G ep,mul_le_mul_of_nonneg_left s G.le,mul_le_mul_of_nonneg_right p ep.le]

theorem Early.sign (h : Early n k e t) (q : 0 < u) (j : u ≤ t)
    (l : SmallRoot n k a) (m : SmallRoot n k b) (r : SmallRoot n k c)
    (v : 0 < a + u*(b+u*c)) (z : Close e t x (a+t*(b+t*c))) : 0 < x := by
  let B := (2:ℝ)^budget n k
  let E := (2:ℝ)^e
  have bp : 0 < B := by unfold B; positivity
  have ep : 0 < E := by unfold E; positivity
  have p := h.pos
  have s := h.small
  have le : -B ≤ b ∧ b ≤ B := abs_le.mp m.le
  have lc : -B ≤ c ∧ c ≤ B := abs_le.mp r.le
  have near : -(E*t^3) ≤ x-(a+t*(b+t*c)) := (abs_le.mp z).1
  have power : E*t^3 ≤ E*t^2 ∧ E*t^2 ≤ E*t :=
    ⟨by nlinarith only [mul_le_mul_of_nonneg_left s (show 0 ≤ E*(t*t) by positivity)],
      by nlinarith only [mul_le_mul_of_nonneg_left s (show 0 ≤ E*t by positivity)]⟩
  have pos {a : ℝ} (nz : a ≠ 0) (k' : SmallRoot n k a) (showing : 0 < a+(2*B+E)*u) :
      (2*B+E)*t < a := by
    have cut : (2*B+E)*t < |a| := h.lean k' nz
    rcases lt_or_gt_of_ne nz with d|d
    · rw [abs_of_neg d] at cut
      linarith only [showing,cut,mul_le_mul_of_nonneg_left j (show 0 ≤ 2*B+E by positivity)]
    rwa [abs_of_pos d] at cut
  by_cases na : a = 0
  · subst a
    rw [zero_add] at v
    have vb := pos_of_mul_pos_right v q.le
    by_cases nb : b = 0
    · subst b
      rw [zero_add] at vb
      have pc := pos_of_mul_pos_right vb q.le
      have tt := pos pc.ne' r (by positivity)
      linarith only [near,mul_lt_mul_of_pos_left tt (show 0 < t*t by positivity),
        mul_pos bp (show 0 < t^3 by positivity)]
    have move := pos nb m (by
      linarith only [vb,mul_le_mul_of_nonneg_left lc.2 q.le,
        mul_pos bp q,mul_pos ep q])
    linarith only [power.1,near,mul_lt_mul_of_pos_left move p,
      mul_le_mul_of_nonneg_left lc.1 (show 0 ≤ t*t by positivity),mul_pos bp (sq_pos_of_pos p)]
  have move := pos na l (by
    have b1 := mul_le_mul_of_nonneg_left le.2 q.le
    have b2 := mul_le_mul_of_nonneg_left lc.2 (show 0 ≤ u*u by positivity)
    linarith only [v,b1,b2,mul_le_mul_of_nonneg_left (j.trans s) (mul_pos bp q).le,mul_pos ep q])
  linarith only [power.1,power.2,near,move,mul_le_mul_of_nonneg_left le.1 p.le,
    mul_le_mul_of_nonneg_left lc.1 (show 0 ≤ t*t by positivity),
    mul_le_mul_of_nonneg_left s (mul_pos bp p).le]

end VertexDecision.Jet
