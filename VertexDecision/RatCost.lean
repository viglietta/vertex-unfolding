import VertexDecision.Integer

noncomputable section
namespace VertexDecision
open Flare
open scoped Classical

def SmallRat (n : ℕ) (x : ℝ) :=
  ∃ a b : ℤ, b ≠ 0 ∧ |a| ≤ 2^n ∧ |b| ≤ 2^n ∧ x = (a:ℝ)/b

def SmallRat2 (n : ℕ) (p : V2) := SmallRat n p.1 ∧ SmallRat n p.2
def SmallRat3 (n : ℕ) (p : V3) := SmallRat n p.1 ∧ SmallRat2 n p.2

namespace SmallRat
variable {n m : ℕ} {x y : ℝ}

theorem mono (a : SmallRat n x) (h : n ≤ m) : SmallRat m x := by
  obtain ⟨u,v,g,r,s,t⟩ := a
  have k : (2:ℤ)^n ≤ 2^m := pow_le_pow_right₀ (by norm_num) h
  exact ⟨u,v,g,r.trans k,s.trans k,t⟩

theorem int (x : ℤ) (h : |x| ≤ 2^n) : SmallRat n (x:ℝ) :=
  ⟨x,1,one_ne_zero,h,by rw [abs_one]; exact one_le_pow₀ (by norm_num),by simp⟩

theorem nat (x : ℕ) (h : x ≤ 2^n) : SmallRat n (x:ℝ) := by
  simpa using int x (n:=n) (by rw [Int.abs_natCast]; exact_mod_cast h)

theorem count (x : ℕ) : SmallRat x (x:ℝ) := nat _ (Nat.lt_two_pow_self).le

theorem zero (n : ℕ) : SmallRat n 0 := by simpa using nat 0 (n:=n) (Nat.zero_le _)
theorem one (n : ℕ) : SmallRat n 1 := by
  simpa using nat 1 (n:=n) (one_le_pow₀ (by decide))
theorem two : SmallRat 1 2 := by simpa using nat 2 (n:=1) le_rfl

theorem neg (a : SmallRat n x) : SmallRat n (-x) := by
  obtain ⟨u,v,g,r,s,rfl⟩ := a
  exact ⟨-u,v,g,by simpa using r,s,by simp [neg_div]⟩

theorem abs (a : SmallRat n x) : SmallRat n |x| := by
  rcases le_total 0 x with h|h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; exact a.neg

theorem inv (a : SmallRat n x) : SmallRat n x⁻¹ := by
  obtain ⟨u,v,g,r,s,rfl⟩ := a
  by_cases h : u=0
  · simpa [h] using zero n
  exact ⟨v,u,h,s,r,by simp⟩

theorem add (a : SmallRat n x) (b : SmallRat m y) : SmallRat (n+m+1) (x+y) := by
  obtain ⟨u,v,g,r,s,rfl⟩ := a
  obtain ⟨p,q,h,t,w,rfl⟩ := b
  have both (z l : ℤ) (a : |z| ≤ 2^n) (b : |l| ≤ 2^m) : |z*l| ≤ 2^(n+m) := by
    rw [abs_mul,pow_add]
    exact mul_le_mul a b (abs_nonneg _) (by positivity)
  refine ⟨u*q+v*p,v*q,mul_ne_zero g h,?_,?_,?_⟩
  · rw [pow_succ,mul_two]
    exact (abs_add_le _ _).trans (add_le_add (both _ _ r w) (both _ _ s t))
  · exact (both _ _ s w).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · have gv : (v:ℝ) ≠ 0 := by exact_mod_cast g
    have hq : (q:ℝ) ≠ 0 := by exact_mod_cast h
    push_cast
    field_simp

theorem sub (a : SmallRat n x) (b : SmallRat m y) : SmallRat (n+m+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

theorem mul (a : SmallRat n x) (b : SmallRat m y) : SmallRat (n+m) (x*y) := by
  obtain ⟨u,v,g,r,s,rfl⟩ := a
  obtain ⟨p,q,h,t,w,rfl⟩ := b
  refine ⟨u*p,v*q,mul_ne_zero g h,?_,?_,?_⟩
  · rw [abs_mul,pow_add]
    exact mul_le_mul r t (abs_nonneg _) (by positivity)
  · rw [abs_mul,pow_add]
    exact mul_le_mul s w (abs_nonneg _) (by positivity)
  · simp [div_mul_div_comm]

theorem div (a : SmallRat n x) (b : SmallRat m y) : SmallRat (n+m) (x/y) := by
  rw [div_eq_mul_inv]
  exact a.mul b.inv

theorem pow (a : SmallRat n x) (k : ℕ) : SmallRat (n*k) (x^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one _
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul a

theorem sum {I : Type} {f : I → ℝ} (s : Finset I) (a : ∀ i ∈ s, SmallRat n (f i)) :
    SmallRat ((n+1)*s.card) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp; exact zero _
  | @insert x s e ih =>
    rw [Finset.card_insert_of_notMem e,Finset.sum_insert e]
    exact ((a x (Finset.mem_insert_self _ _)).add
      (ih (fun i t => a i (Finset.mem_insert_of_mem t)))).mono (by rw [Nat.mul_succ]; omega)

theorem le (a : SmallRat n x) : |x| ≤ 2^n := by
  obtain ⟨u,v,g,r,_,rfl⟩ := a
  have w : (1:ℝ) ≤ |(v:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |v| from Int.add_one_le_of_lt (abs_pos.mpr g))
  rw [abs_div]
  exact (div_le_self (abs_nonneg _) w).trans (by exact_mod_cast r)

theorem gap (a : SmallRat n x) (h : x ≠ 0) : (2^n:ℝ)⁻¹ ≤ |x| := by
  have p : 0 < |x|⁻¹ := inv_pos.mpr (abs_pos.mpr h)
  have b : |x|⁻¹ ≤ (2:ℝ)^n := by rw [← abs_inv]; exact a.inv.le
  simpa using one_div_le_one_div_of_le p b

theorem toRat (a : SmallRat n x) : ∃ q : ℚ, (q:ℝ) = x := by
  obtain ⟨u,v,_,_,_,rfl⟩ := a
  exact ⟨(u:ℚ)/v,by simp⟩

theorem rat (q : ℚ) : ∃ n, SmallRat n (q:ℝ) := by
  let n := q.num.natAbs + q.den
  refine ⟨n,q.num,q.den,by exact_mod_cast q.den_ne_zero,?_,?_,?_⟩
  · rw [← Int.natCast_natAbs]
    exact_mod_cast (show q.num.natAbs ≤ 2^n from (Nat.le_add_right _ _).trans Nat.lt_two_pow_self.le)
  · rw [Int.abs_natCast]
    exact_mod_cast (show q.den ≤ 2^n from (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le)
  · simp [Rat.cast_def]

theorem fraction (a : SmallRat n x) :
    ∃ t : Dilation.Fraction, t.real = x ∧ |t.num| ≤ 2^n ∧ t.den ≤ 2^n := by
  obtain ⟨u,v,g,r,s,rfl⟩ := a
  rcases lt_or_gt_of_ne g with h|h
  · refine ⟨⟨-u,v.natAbs,Int.natAbs_pos.mpr g⟩,?_,by simpa using r,?_⟩
    · simp [Dilation.Fraction.real,abs_of_neg (show (v:ℝ)<0 by exact_mod_cast h)]
    · rw [← Int.natCast_natAbs] at s
      exact_mod_cast s
  · refine ⟨⟨u,v.natAbs,Int.natAbs_pos.mpr g⟩,?_,r,?_⟩
    · simp [Dilation.Fraction.real,abs_of_pos (show (v:ℝ)>0 by exact_mod_cast h)]
    · rw [← Int.natCast_natAbs] at s
      exact_mod_cast s

end SmallRat
end VertexDecision
