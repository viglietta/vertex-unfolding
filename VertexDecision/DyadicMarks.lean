import VertexDecision.DyadicSize

namespace VertexDecision.Dyadic

def tag {k : ℕ} (i : Fin k) (m : ℕ) (q : ℚ) : ℤ := ⌊q*2^m⌋*2^k+i.val
def mark {k : ℕ} (i : Fin k) (m : ℕ) (q : ℚ) : ℚ := (tag i m q:ℚ)/2^(m+k)

variable {k m : ℕ} {i j : Fin k} {q r : ℚ} {x : ℝ}

theorem same_mark (e : mark i m q = mark j m r) : i = j := by
  have eq : tag i m q = tag j m r := by
    exact_mod_cast (div_left_inj₀ (by positivity : (2:ℚ)^(m+k) ≠ 0)).mp e
  have rem (q : ℚ) (i : Fin k) : tag i m q % 2^k = i.val := by
    have w : (i.val:ℤ) < 2^k := by exact_mod_cast i.isLt.trans Nat.lt_two_pow_self
    unfold tag
    rw [mul_comm,add_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by positivity) w]
  exact Fin.ext (by exact_mod_cast (rem q i).symm.trans ((congrArg (· % 2^k) eq).trans (rem r j)))

theorem mark_close (i : Fin k) (m : ℕ) (q : ℚ) :
    |(mark i m q:ℝ) - (q:ℝ)| ≤ (2^m:ℝ)⁻¹ := by
  have a : (i.val:ℝ) < 2^k := by exact_mod_cast i.isLt.trans Nat.lt_two_pow_self
  have b : (⌊q*2^m⌋:ℝ) ≤ (q:ℝ)*2^m := by exact_mod_cast Int.floor_le (q*2^m)
  have c : (q:ℝ)*2^m < (⌊q*2^m⌋:ℝ)+1 := by exact_mod_cast Int.lt_floor_add_one (q*2^m)
  have e : (mark i m q:ℝ) = ((⌊q*2^m⌋:ℝ) + i.val / (2:ℝ)^k)/2^m := by
    unfold mark tag
    push_cast
    rw [pow_add]
    field_simp
  have t := (div_lt_one (by positivity)).mpr a
  have y : 0 ≤ (i.val:ℝ)/(2:ℝ)^k := by positivity
  rw [e,abs_le,← one_div]
  constructor
  · rw [neg_div',le_sub_iff_add_le,← le_sub_iff_add_le',← sub_div,le_div_iff₀ (by positivity)]
    linarith
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),add_mul,one_div,inv_mul_cancel₀ (by positivity)]
  linarith

theorem mark_ok (i : Fin k) (bound : |x| ≤ 2^m)
    (err : |(q:ℝ)-x| ≤ (2^(m+1):ℝ)⁻¹) :
    SmallRat (2*m+k+2) (mark i (m+1) q:ℝ) ∧ |(mark i (m+1) q:ℝ)-x| ≤ (2^m:ℝ)⁻¹ := by
  have h : |(mark i (m+1) q:ℝ)-x| ≤ (2^m:ℝ)⁻¹ := by
    rw [← half m]
    exact (abs_sub_le _ (q:ℝ) _).trans (add_le_add (mark_close _ _ _) err)
  refine ⟨⟨tag i (m+1) q,(2:ℤ)^(m+1+k),by positivity,?_,?_,by simp [mark]⟩,h⟩
  · have d : |(mark i (m+1) q:ℝ)| ≤ 2^(m+1) := by
      have h' := h.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
      have e := abs_sub_le (mark i (m+1) q:ℝ) x 0
      rw [sub_zero,sub_zero] at e
      rw [pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=m)]
    rw [mark,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat,abs_div,
      abs_of_pos (by positivity : (0:ℝ)<2^(m+1+k)),div_le_iff₀ (by positivity),← pow_add] at d
    rw [show 2*m+k+2=m+1+(m+1+k) by omega]
    exact_mod_cast d
  rw [abs_of_pos (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end VertexDecision.Dyadic
