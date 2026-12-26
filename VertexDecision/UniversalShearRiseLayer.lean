import VertexDecision.UniversalWideTimeRaw
import VertexDecision.UniversalRampFront

noncomputable section
namespace VertexDecision.Universal.Shear
open Cap Cap.Pins Tilt Flare Filter _root_.Topology
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false


theorem signTick {f g : ℝ → ℝ} {m n N : ℕ} (le : m+n+1 ≤ N)
    (u : ContinuousAt f 0) (v : ContinuousAt g 0)
    (a : ∀ {s : Seeds} {d d'}, Twin s 1 d d' → Twin s m (f d) (f d'))
    (b : ∀ {s : Seeds} {d d'}, Twin s 1 d d' → Twin s n (g d) (g d'))
    (h : f 0 < g 0) :
    f (Sampling.tick N 3) < g (Sampling.tick N 3) := by
  have eq : ∀ᶠ d : ℝ in 𝓝[>] 0, f d < g d :=
    (u.eventually_lt v h).filter_mono nhdsWithin_le_nhds
  obtain ⟨_,_,_,d,_,s,p,z,_,_,_,l,_⟩ :=
    Sampling.replace N (P:=fun _ _ _ d _ => f d < g d)
      (.of_forall fun _ => .of_forall fun _ => .of_forall fun _ =>
        eq.mono fun _ e => .of_forall fun _ => e)
  exact ((a l).lt (b l) z le).mp p

theorem launch {f g : ℝ → ℝ} {n N : ℕ} (le : 4*n+5 ≤ N)
    (u : ContinuousAt f 0) (v : ContinuousAt g 0)
    (a : ∀ {s : Seeds} {d d'}, Twin s 1 d d' → Twin s n (f d) (f d'))
    (b : ∀ {s : Seeds} {d d'}, Twin s 1 d d' → Twin s n (g d) (g d'))
    (c : SmallRat n (f 0)) (e : SmallRat n (g 0)) (h : g 0 < f 0) :
    ((2:ℝ)^(2*n+2))⁻¹ < f (Sampling.tick N 3) - g (Sampling.tick N 3) ∧
    f (Sampling.tick N 3) < (2:ℝ)^(n+1) := by
  constructor
  · have l : ((2:ℝ)^(2*n+2))⁻¹ < f 0 - g 0 := by
      have k := (c.sub e).gap (sub_pos.mpr h).ne'
      rw [abs_of_pos (sub_pos.mpr h)] at k
      refine lt_of_lt_of_le ?_ k
      rw [← one_div,← one_div]
      exact one_div_lt_one_div_of_lt (by positivity)
        (pow_lt_pow_right₀ (by norm_num) (by omega))
    have low := (SmallRat.two.pow (2*n+2)).inv
    rw [one_mul] at low
    exact signTick (f:=fun _ => _) (g:=fun d => f d - g d)
      (m:=2*n+2) (n:=n+n+1) (by omega) continuousAt_const (u.sub v)
      (fun _ => Twin.fixed low) (fun d => (a d).sub (b d)) l
  have high := SmallRat.two.pow (n+1)
  rw [one_mul] at high
  exact signTick (g:=fun _ => _) (by omega : n+(n+1)+1 ≤ N)
    u continuousAt_const a (fun _ => Twin.fixed high)
    ((le_abs_self _).trans_lt (c.le.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))))

theorem scale_gap (n d : ℕ) (B : ℚ) :
    4*((Dyadic.scale n d B).ε:ℝ) ≤ ((2:ℝ)^(2*n+2))⁻¹ := by
  rw [(Dyadic.scale_ok n d B).2.2.2.2.1]
  apply le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 4))
  rw [← div_eq_mul_inv,← one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,show (4:ℝ) = 2^2 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem scale_margin {n m d : ℕ} {B : ℚ} {z : ℝ} (c : SmallRat m (B:ℝ)) (size : m+5 ≤ n)
    (t : z < 2^(n+1)) :
    4*(8*((B:ℝ)+1)+1) ≤ ((Dyadic.scale n d B).H:ℝ)-z := by
  rw [(Dyadic.scale_ok n d B).1,pow_add]
  have h : (2:ℝ)^(m+5) ≤ 2^n := pow_le_pow_right₀ (by norm_num) size
  rw [pow_add] at h
  rw [pow_succ] at t
  have p : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  linarith only [p,t,h,(le_abs_self _).trans c.le]

end VertexDecision.Universal.Shear
