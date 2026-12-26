import VertexDecision.RatDistinct
import VertexDecision.WallCost

noncomputable section
namespace VertexDecision.Cap.WallLine
open Flare

variable {C : Frame} {n : ℕ} {ε : ℝ}

theorem length_range (y : SmallRat2 n C.span) (e : C.span.1 ≠ 0) :
    (2^n:ℝ)⁻¹ ≤ C.length ∧ C.length ≤ 2^(n+1) := by
  have l : |C.span.1| ≤ C.length := by
    rw [Frame.length,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by unfold sq2 dot2; nlinarith [sq_nonneg C.span.2])
  refine ⟨(y.1.gap e).trans l,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  have a := pow_le_pow_left₀ (abs_nonneg _) y.1.le 2
  have b := pow_le_pow_left₀ (abs_nonneg _) y.2.le 2
  rw [sq_abs] at a b
  rw [pow_succ (2:ℝ) n]
  unfold sq2 dot2
  nlinarith

theorem Frame.Good.rate_range (y : SmallRat2 n C.span) (e : C.span.1 ≠ 0)
    (p : 0 < ε) (q : SmallRat n ε) (g : C.Good) :
    |2*ε/C.length| ≤ 2^(2*n+1) ∧ (2^(2*n+1):ℝ)⁻¹ ≤ 3*ε/C.length - 2*ε/C.length := by
  obtain ⟨l,u⟩ := length_range y e
  have m := q.le
  have k := q.gap p.ne'
  rw [abs_of_pos p] at m k
  have s := g.length_pos
  constructor
  · rw [abs_of_pos (by positivity),div_le_iff₀ s]
    apply le_trans _ (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (2:ℝ)^(2*n+1)))
    rw [pow_succ,two_mul n,pow_add]
    have h : 2*(2:ℝ)^n = 2^n * 2^n * 2 * (2^n:ℝ)⁻¹ := by field_simp
    rw [← h]
    exact mul_le_mul_of_nonneg_left m (by norm_num)
  rw [← sub_div,show 3*ε-2*ε = ε by ring,le_div_iff₀ s]
  apply (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (2^(2*n+1):ℝ)⁻¹)).trans
  rw [show 2*n+1=n+(n+1) by omega,pow_add]
  have h : ((2:ℝ)^n*2^(n+1))⁻¹*2^(n+1) = (2^n:ℝ)⁻¹ := by field_simp
  rwa [h]

def rateCost (n m : ℕ) := 2*(2*n+1)+(4*(m*4+1)+1)+1

theorem varied_cost {W : Type} [Fintype W] {T : W → Frame}
    (p : 0 < ε) (q : SmallRat n ε) (g : ∀ w, (T w).Good)
    (ne : ∀ w, (T w).span.1 ≠ 0) (y : ∀ w, SmallRat2 n (T w).span) :
    ∃ α : W → ℝ, (∀ w, SmallRat (rateCost n (Fintype.card W)) (α w)) ∧
      (∀ w, (T w).Regular ε (α w)) ∧ Varied T α := by
  let a w := 2*ε/(T w).length
  let b w := 3*ε/(T w).length
  let v w x (i : Bool × Bool) := velocity (T w) x i.1 i.2
  have cap w := (g w).rate_range (y w) (ne w) p q
  have dv (w : W) (x : ℝ) (hx : a w < x) (_ : x < b w) : Function.Injective (v w x) := by
    have good := (g w).length_pos
    have nz : x ≠ 0 := ((by unfold a;positivity : 0 < a w).trans hx).ne'
    rintro ⟨i,j⟩ ⟨k,l⟩ eq
    have t := mul_right_cancel₀ nz (mul_right_cancel₀ (ne w) (sub_left_inj.mp eq))
    obtain ⟨_,e,f⟩ := code_unique (show code 0 i j = code 0 k l by exact_mod_cast t)
    exact Prod.ext e f
  have ax (w : W) (i : Bool × Bool) : Function.Injective (fun x => v w x i) := by
    intro x y e
    exact mul_left_cancel₀ (show (code 0 i.1 i.2:ℝ) ≠ 0 by exact_mod_cast code_ne _ _ _)
      (mul_right_cancel₀ (ne w) (sub_left_inj.mp e))
  obtain ⟨α,t,h,l⟩ := SmallRat.distinct a b v (fun w => (cap w).1) (fun w => (cap w).2) dv ax
  have eq : SmallRat.trials W (Bool × Bool) = 4*(Fintype.card W*4+1)+1 := by
    simp [SmallRat.trials]
  refine ⟨α,fun w => ?_,fun w => ?_,fun w b i => h w (b,i),?_⟩
  · unfold rateCost
    rw [← eq]
    exact (t w).1
  · exact ⟨(div_lt_iff₀ (g w).length_pos).mp (t w).2.1,(lt_div_iff₀ (g w).length_pos).mp (t w).2.2⟩
  exact l

end VertexDecision.Cap.WallLine
