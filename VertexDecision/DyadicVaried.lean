import VertexDecision.DyadicRate

namespace VertexDecision.Dyadic
open Flare Cap.WallLine

variable {n m : ℕ} {a : ℚ}

def origins (n : ℕ) (a : ℚ) (f : Fin m → Input) : Row m → ℚ
  | none => 0
  | some (k,b,i) => (code 0 b i:ℚ)*base n a (f k)*(f k).dx - (f k).drift

def rate (n : ℕ) (a : ℚ) (f : Fin m → Input) (k : Fin m) : ℚ :=
  base n a (f k) + delta n (f k) k (choose (origins n a f) n)

theorem code_mul (k : ℕ) (b i : Bool) : code k b i = code 0 b i * (2*k + 1) := by
  cases b <;> cases i <;> simp [Cap.WallLine.code]

variable {C : Frame} {f : Fin m → Input} {k : Fin m}

theorem agrees (h : Matches (f k) C) (ne : C.span.1 ≠ 0) (a : ℚ) (n : ℕ) (b i : Bool) :
    velocity C (rate n a f k) b i =
      (affine (origins n a f) n (choose (origins n a f) n) (some (k,b,i)):ℝ) := by
  simp only [velocity,rate,affine,delta,origins,slope,Rat.cast_add,Rat.cast_sub,Rat.cast_div,
    Rat.cast_mul,Rat.cast_intCast,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one,h.x,h.z]
  rw [code_mul k.val b i]
  push_cast
  field_simp
  ring

theorem rate_ok (h : Matches (f k) C) (x : SmallRat2 n C.span)
    (g : C.Good) (ne : C.span.1 ≠ 0) (p : 0 < (a:ℝ)) (q : SmallRat n a) :
    SmallRat (16*n+6*m+41) (rate n a f k:ℝ) ∧ C.Regular a (rate n a f k) := by
  obtain ⟨s,l,u⟩ := base_bound h x p q
  obtain ⟨d,e⟩ := delta_bound h x ne k (choose (origins n a f) n)
  have b := (g.rate_range x ne p q).2
  have r : (2^(2*n+1):ℝ)⁻¹ = 8 * (2^(2*n+4):ℝ)⁻¹ := by
    rw [show 2*n+4=2*n+1+3 by omega,pow_add (2:ℝ) (2*n+1) 3]
    field_simp
    ring
  rw [r] at b
  have t : (0:ℝ) < (2^(2*n+4):ℝ)⁻¹ := by positivity
  rw [rate,Rat.cast_add]
  refine ⟨(s.add d).mono (by omega),(div_lt_iff₀ g.length_pos).mp ?_,
    (lt_div_iff₀ g.length_pos).mp ?_⟩ <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2]

theorem varied {W : Type} (T : W → Frame) (r : W ↪ Fin m) (v : Fin m → Input)
    (h : ∀ w, Matches (v (r w)) (T w)) (x : ∀ w, SmallRat2 n (T w).span)
    (g : ∀ w, (T w).Good) (ne : ∀ w, (T w).span.1 ≠ 0)
    (p : 0 < (a:ℝ)) (q : SmallRat n a) :
    let α := fun w => (rate n a v (r w):ℝ)
    (∀ w, SmallRat (16*n+6*m+41) (α w)) ∧ (∀ w, (T w).Regular a (α w)) ∧ Varied T α := by
  have good := choose_good (origins n a v) n
  have d w := rate_ok (h w) (x w) (g w) (ne w) p q
  refine ⟨fun w => (d w).1,fun w => (d w).2,?_,?_⟩
  · intro w b i e
    rw [agrees (h w) (ne w)] at e
    have u : affine (origins n a v) n (choose (origins n a v) n) none = 0 := by simp [affine,origins,slope]
    have z := good ((Rat.cast_injective (α:=ℝ) (by simpa using e :
      (affine (origins n a v) n (choose (origins n a v) n) (some (r w,b,i)):ℝ) = (↑(0:ℚ):ℝ))).trans u.symm)
    cases z
  rintro ⟨w,b,i⟩ ⟨y,c,j⟩ eq
  simp only [agrees (h w) (ne w),agrees (h y) (ne y)] at eq
  have k := Option.some.inj (good (Rat.cast_injective eq))
  obtain ⟨a,b⟩ := Prod.mk.inj k
  exact Prod.ext (r.injective a) b

end VertexDecision.Dyadic
