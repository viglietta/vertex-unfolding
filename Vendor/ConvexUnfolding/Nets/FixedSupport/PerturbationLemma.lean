module

public import ConvexUnfolding.Nets.FixedSupport.RowChecker
public import ConvexUnfolding.Polyhedron.DyadicBounds
public import ConvexUnfolding.Polyhedron.Source.SourcePrecisionBudget

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The abstract perturbation theorem and the soundness of `RowChecker.rowOK`.

* `theoremA` is the uniform perturbation bound (Theorem A of
  the design notes, combining Corollary 3 with
  Lemmas 4 and 5): a correlated lower bound `K/T` on the row, a perturbation
  bounded by `P·ε/T` with `P ≤ 2^259·K` and `ε ≤ 2^-260`, forces the whole row
  to be `≥ K/(2T) > 0`.
* `rowOK_sound` is the box case analysis (Lemma 2 / Corollary 3) composed with
  `theoremA`: if `RowChecker.rowOK` accepts a reified row, then the actual
  integer-scaled support value
      base + c0 t0 + c1 t1 + c2 t2 + c3 t3 + pert
  is strictly positive for EVERY relief vector in the box
      t3 = 1/T,  f_i/T ≤ t_i < 1/2  (i<3),  T ≥ 1,
  and EVERY perturbation with `|pert| ≤ (68·dh·sens/2^768)·ε/T`, `0 ≤ ε ≤ 2^-260`.
* `checkRows_sound` lifts it to a whole block.

Everything here is about the reified integer data.  -/

set_option maxHeartbeats 1000000

@[expose] public section
namespace ConvexUnfolding.SectionG.RowChecker
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.DyadicBounds

/-! ### The abstract perturbation theorem (Theorem A). -/

/-- Uniform perturbation bound.  Given a correlated lower bound `K/T ≤ rowCorr`,
a one-sided perturbation bound `-(P·eps/T) ≤ pert`, nonnegativity `0 ≤ P`, the
Lemma 5 sensitivity bound `P ≤ B·K`, and `0 ≤ eps ≤ E` with `B·E ≤ 1/2`, the
perturbed row is at least `K/(2T) > 0`. -/
theorem theoremA (K T rowCorr pert P eps B E : Rat)
    (hK : 0 < K) (hT : 0 < T)
    (hcorr : K / T ≤ rowCorr)
    (hpert : -(P * eps / T) ≤ pert)
    (hP : 0 ≤ P) (hPB : P ≤ B * K)
    (heps : 0 ≤ eps) (hepsE : eps ≤ E)
    (hBE : B * E ≤ 1/2) :
    K/(2*T) ≤ rowCorr + pert ∧ 0 < K/(2*T) := by
  have h1 : P * eps ≤ P * E := Rat.mul_le_mul_of_nonneg_left hepsE hP
  have h2 : P * E ≤ (B * K) * E := Rat.mul_le_mul_of_nonneg_right hPB (Rat.le_trans heps hepsE)
  have h3 : K * (B * E) ≤ K * (1/2) := Rat.mul_le_mul_of_nonneg_left hBE (Rat.le_of_lt hK)
  have hPe : P * eps ≤ K / 2 := by grind
  have hu : 0 < 1/T := CircuitBounds.inverse_positive T hT
  have eKT  : K / T = K * (1/T) := by grind
  have ePeT : P * eps / T = (P*eps) * (1/T) := by grind
  have eK2T : K / (2*T) = (K/2) * (1/T) := by grind
  have hKhalf : 0 < K/2 := by grind
  have hstep : (K/2) * (1/T) ≤ (K - P*eps) * (1/T) :=
    Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt hu)
  have hdist : (K - P*eps) * (1/T) = K*(1/T) - (P*eps)*(1/T) := by grind
  rw [eKT] at hcorr
  rw [ePeT] at hpert
  refine ⟨?_, ?_⟩
  · rw [eK2T]; grind
  · rw [eK2T]; exact Rat.mul_pos hKhalf hu

/-! ### The box decomposition (Corollary 3). -/

/-- Value `f_i = num/den`. -/
def fval (num den : Int) : Rat := (num:Rat)/den

/-- The contribution of one coordinate to `rowCorr - mval`. -/
def term (c : Int) (t : Rat) : Rat := (c:Rat)*t - ((min 0 c : Int):Rat)

/-- The integer-scaled correlated row. -/
def rowCorr (r : Row) (t0 t1 t2 t3 : Rat) : Rat :=
  (r.base:Rat) + r.c0*t0 + r.c1*t1 + r.c2*t2 + r.c3*t3

/-- The exact sensitivity bound `P = 68·dh·sens / 2^768`. -/
def Pval (g : Globals) (r : Row) : Rat := (pint g r : Rat) / power 768

theorem term_of_nonneg (c : Int) (t : Rat) (hc : 0 ≤ c) : term c t = (c:Rat)*t := by
  have hm : min 0 c = 0 := by omega
  unfold term; rw [hm]; grind

theorem term_of_neg (c : Int) (t : Rat) (hc : c < 0) : term c t = (-(c:Rat))*(1-t) := by
  have hm : min 0 c = c := by omega
  unfold term; rw [hm]; grind

theorem term_nonneg (c : Int) (t : Rat) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ term c t := by
  by_cases hc : 0 ≤ c
  · have hcr : (0:Rat) ≤ (c:Rat) := by exact_mod_cast hc
    rw [term_of_nonneg c t hc]; exact Rat.mul_nonneg hcr h0
  · have hc' : c < 0 := by omega
    rw [term_of_neg c t hc']
    exact Rat.mul_nonneg (show (0:Rat) ≤ -(c:Rat) by
      have : (c:Rat) ≤ 0 := by exact_mod_cast (show c ≤ 0 by omega)
      grind) (by grind)

/-- `rowCorr = mval + Σ term c_i t_i`. -/
theorem rowCorr_decomp (r : Row) (t0 t1 t2 t3 : Rat) :
    rowCorr r t0 t1 t2 t3 =
      ((mval r : Int):Rat) + term r.c0 t0 + term r.c1 t1 + term r.c2 t2 + term r.c3 t3 := by
  unfold rowCorr term mval
  have e : ((r.base + min 0 r.c0 + min 0 r.c1 + min 0 r.c2 + min 0 r.c3 : Int):Rat)
      = (r.base:Rat) + ((min 0 r.c0:Int):Rat) + ((min 0 r.c1:Int):Rat)
        + ((min 0 r.c2:Int):Rat) + ((min 0 r.c3:Int):Rat) := by grind
  rw [e]; grind

/-- `mval ≤ rowCorr` over the box (each coordinate term is nonnegative). -/
theorem rowCorr_ge_mval (r : Row) (t0 t1 t2 t3 : Rat)
    (b0 : 0 ≤ t0) (u0 : t0 ≤ 1) (b1 : 0 ≤ t1) (u1 : t1 ≤ 1)
    (b2 : 0 ≤ t2) (u2 : t2 ≤ 1) (b3 : 0 ≤ t3) (u3 : t3 ≤ 1) :
    ((mval r : Int):Rat) ≤ rowCorr r t0 t1 t2 t3 := by
  rw [rowCorr_decomp]
  have h0 := term_nonneg r.c0 t0 b0 u0
  have h1 := term_nonneg r.c1 t1 b1 u1
  have h2 := term_nonneg r.c2 t2 b2 u2
  have h3 := term_nonneg r.c3 t3 b3 u3
  grind

/-- `term c_j t_j ≤ rowCorr` given `mval ≥ 0` and the other terms nonnegative. -/
theorem rowCorr_ge_term (r : Row) (t0 t1 t2 t3 : Rat)
    (hm : 0 ≤ ((mval r : Int):Rat))
    (b0 : 0 ≤ t0) (u0 : t0 ≤ 1) (b1 : 0 ≤ t1) (u1 : t1 ≤ 1)
    (b2 : 0 ≤ t2) (u2 : t2 ≤ 1) (b3 : 0 ≤ t3) (u3 : t3 ≤ 1) :
    term r.c0 t0 ≤ rowCorr r t0 t1 t2 t3 ∧ term r.c1 t1 ≤ rowCorr r t0 t1 t2 t3 ∧
      term r.c2 t2 ≤ rowCorr r t0 t1 t2 t3 ∧ term r.c3 t3 ≤ rowCorr r t0 t1 t2 t3 := by
  rw [rowCorr_decomp]
  have h0 := term_nonneg r.c0 t0 b0 u0
  have h1 := term_nonneg r.c1 t1 b1 u1
  have h2 := term_nonneg r.c2 t2 b2 u2
  have h3 := term_nonneg r.c3 t3 b3 u3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ### Powers of two and the sensitivity conversion. -/

theorem cast_two_pow (n : Nat) : (((2:Int)^n : Int) : Rat) = power n := by
  induction n with
  | zero => simp [power]
  | succ k ih => rw [Int.pow_succ, power_succ, ← ih]; grind

theorem pertThreshold_rat : ((pertThreshold : Int) : Rat) = power 259 * power 768 := by
  rw [pertThreshold_eq, ← cast_two_pow 259, ← cast_two_pow 768]
  grind

/-- Division core with an OPAQUE denominator `W` (so `grind` never expands a
power of two into a large literal). -/
theorem div_le_core (p : Rat) (A W K : Rat) (hW : 0 < W)
    (h : p ≤ A * W * K) : p / W ≤ A * K := by
  have hv : 0 < 1/W := CircuitBounds.inverse_positive W hW
  have hne : W ≠ 0 := by grind
  have hmul : p * (1/W) ≤ (A * W * K) * (1/W) :=
    Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hv)
  have hcancel : (A * W * K) * (1/W) = A * K := by grind
  have hdiv : p / W = p * (1/W) := by grind
  rw [hdiv]; grind

theorem div_nonneg_core (p W : Rat) (hW : 0 < W) (hp : 0 ≤ p) : 0 ≤ p / W := by
  have hv : 0 < 1/W := CircuitBounds.inverse_positive W hW
  have hdiv : p / W = p * (1/W) := by grind
  rw [hdiv]; exact Rat.mul_nonneg hp (Rat.le_of_lt hv)

/-- `Pval = pint/2^768 ≤ 2^259·K` whenever `pint ≤ 2^259·2^768·K`. -/
theorem pval_of_int (g : Globals) (r : Row) (K : Rat)
    (h : (pint g r : Rat) ≤ power 259 * power 768 * K) :
    Pval g r ≤ power 259 * K :=
  div_le_core (pint g r : Rat) (power 259) (power 768) K (power_pos 768) h

theorem Pval_nonneg (g : Globals) (r : Row) (hdh : 0 < g.dh) (hsens : 0 ≤ r.sens) :
    0 ≤ Pval g r := by
  have hpi : (0:Int) ≤ pint g r := by
    unfold pint
    have h1 : (0:Int) ≤ 68 * g.dh := by omega
    exact Int.mul_nonneg h1 hsens
  have hpint : 0 ≤ (pint g r : Rat) := by exact_mod_cast hpi
  exact div_nonneg_core _ _ (power_pos 768) hpint

/-- `B·E = 2^259·2^-260 = 1/2`. -/
theorem bBE : power 259 * (1/power 260) ≤ 1/2 := by
  have hp : 0 < power 259 := power_pos 259
  have e : power 260 = power 259 * 2 := power_succ 259
  rw [e]
  generalize power 259 = A at hp ⊢
  have hne : A ≠ 0 := by grind
  have key : A * (1/(A*2)) = 1/2 := by grind
  grind

/-! ### Box facts, case analysis and soundness. -/

/-- The conclusion package of one accepted lower-bound case. -/
def Good (g : Globals) (r : Row) (T t0 t1 t2 t3 : Rat) : Prop :=
  ∃ K : Rat, 0 < K ∧ K / T ≤ rowCorr r t0 t1 t2 t3 ∧ Pval g r ≤ power 259 * K

theorem good_pos (g : Globals) (r : Row) (T t0 t1 t2 t3 eps pert : Rat)
    (hT : 0 < T) (heps0 : 0 ≤ eps) (hepsE : eps ≤ 1/power 260)
    (hP0 : 0 ≤ Pval g r)
    (hpert : -(Pval g r * eps / T) ≤ pert)
    (hgood : Good g r T t0 t1 t2 t3) :
    0 < rowCorr r t0 t1 t2 t3 + pert := by
  obtain ⟨K, hK, hcorr, hPB⟩ := hgood
  have h := theoremA K T (rowCorr r t0 t1 t2 t3) pert (Pval g r) eps (power 259) (1/power 260)
    hK hT hcorr hpert hP0 hPB heps0 hepsE bBE
  grind

/-- `K/T ≤ K` for `K ≥ 0`, `T ≥ 1`. -/
theorem div_le_self_core (K T : Rat) (hK : 0 ≤ K) (hT : 1 ≤ T) : K / T ≤ K := by
  have hTp : 0 < T := by grind
  have hu : 1/T ≤ 1/1 := (CircuitBounds.positive_inverse_bound T 1 (by grind) hT).2
  have h1 : K * (1/T) ≤ K * 1 := Rat.mul_le_mul_of_nonneg_left (by grind) hK
  have hdiv : K / T = K * (1/T) := by grind
  rw [hdiv]; grind

/-- Box facts derived from the explicit relief box. -/
theorem box_unit (T f t : Rat) (hT : 1 ≤ T) (hf : 0 < f) (hlo : f / T ≤ t) (hhi : t < 1/2) :
    0 ≤ t ∧ t ≤ 1 := by
  have hTp : 0 < T := by grind
  have hu : 0 < 1/T := CircuitBounds.inverse_positive T hTp
  have hfT : 0 < f * (1/T) := Rat.mul_pos hf hu
  have hdiv : f / T = f * (1/T) := by grind
  constructor <;> grind

theorem guard_unit (T t3 : Rat) (hT : 1 ≤ T) (ht3 : t3 = 1/T) : 0 < t3 ∧ t3 ≤ 1 := by
  have hTp : 0 < T := by grind
  have hu : 1/T ≤ 1/1 := (CircuitBounds.positive_inverse_bound T 1 (by grind) hT).2
  subst ht3
  exact ⟨CircuitBounds.inverse_positive T hTp, by grind⟩

/-- Case (c) helper: a baseline coefficient `c ≤ -1`, `K = |c|/2`. -/
theorem caseC_good (g : Globals) (r : Row) (R T : Rat) (c : Int) (t : Rat)
    (hT : 1 ≤ T) (hc : c ≤ -1) (hhi : t < 1/2) (hterm : term c t ≤ R)
    (h2 : 2 * pint g r < pertThreshold * (-c)) :
    ∃ K : Rat, 0 < K ∧ K / T ≤ R ∧ Pval g r ≤ power 259 * K := by
  have hc1 : (1:Int) ≤ -c := by omega
  have hc1R : (1:Rat) ≤ ((-c:Int):Rat) := by exact_mod_cast hc1
  have hcR : (c:Rat) ≤ -1 := by grind
  have hK : 0 < -(c:Rat) / 2 := by grind
  refine ⟨-(c:Rat) / 2, hK, ?_, ?_⟩
  · have ht := term_of_neg c t (by omega)
    have hm : (-(c:Rat)) * (1/2) ≤ (-(c:Rat)) * (1 - t) :=
      Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
    have hKle : -(c:Rat) / 2 ≤ R := by rw [ht] at hterm; grind
    exact Rat.le_trans (div_le_self_core _ T (Rat.le_of_lt hK) hT) hKle
  · apply pval_of_int
    have hc2 : ((2 * pint g r : Int):Rat) < ((pertThreshold * (-c) : Int):Rat) := by
      exact_mod_cast h2
    have e1 : ((2 * pint g r : Int):Rat) = 2 * ((pint g r : Int):Rat) := by grind
    have e2 : ((pertThreshold * (-c) : Int):Rat) = ((pertThreshold:Int):Rat) * (-(c:Rat)) := by grind
    rw [e1, e2, pertThreshold_rat] at hc2
    generalize power 259 * power 768 = M at hc2 ⊢
    grind

/-- Case (d) helper: a baseline coefficient `c ≥ 1`, `K = c·f`. -/
theorem caseD_good (g : Globals) (r : Row) (R T : Rat) (c num den : Int) (t : Rat)
    (_hT : 1 ≤ T) (hc : 1 ≤ c) (hden : 0 < den) (hf : 0 < fval num den)
    (hlo : fval num den / T ≤ t) (hterm : term c t ≤ R)
    (h2 : pint g r * den < pertThreshold * (c * num)) :
    ∃ K : Rat, 0 < K ∧ K / T ≤ R ∧ Pval g r ≤ power 259 * K := by
  have hcR : (1:Rat) ≤ (c:Rat) := by exact_mod_cast hc
  have hdR : (0:Rat) < (den:Rat) := by exact_mod_cast hden
  refine ⟨(c:Rat) * fval num den, Rat.mul_pos (by grind) hf, ?_, ?_⟩
  · have ht := term_of_nonneg c t (by omega)
    have hm : (c:Rat) * (fval num den / T) ≤ (c:Rat) * t :=
      Rat.mul_le_mul_of_nonneg_left hlo (by grind)
    have he : (c:Rat) * fval num den / T = (c:Rat) * (fval num den / T) := by grind
    rw [he]; rw [ht] at hterm; exact Rat.le_trans hm hterm
  · apply pval_of_int
    have hc2 : ((pint g r * den : Int):Rat) < ((pertThreshold * (c * num) : Int):Rat) := by
      exact_mod_cast h2
    have e1 : ((pint g r * den : Int):Rat) = ((pint g r : Int):Rat) * (den:Rat) := by grind
    have e2 : ((pertThreshold * (c * num) : Int):Rat)
        = ((pertThreshold:Int):Rat) * ((c:Rat) * (num:Rat)) := by grind
    rw [e1, e2, pertThreshold_rat] at hc2
    have hq : fval num den * (den:Rat) = (num:Rat) := by unfold fval; grind
    generalize power 259 * power 768 = M at hc2 ⊢
    generalize fval num den = q at hq ⊢
    generalize ((pint g r : Int):Rat) = p at hc2 ⊢
    have hn : ¬ (M * ((c:Rat) * q) < p) := by
      intro hlt
      have h3 := Rat.mul_lt_mul_of_pos_right hlt hdR
      have e : M * ((c:Rat) * q) * (den:Rat) = M * ((c:Rat) * (num:Rat)) := by
        rw [← hq]; grind
      rw [e] at h3
      grind
    grind

/-- Soundness of the per-row checker, uniformly over the relief box and every
admissible active-guard perturbation (Theorem A for one reified row). -/
theorem rowOK_sound (g : Globals) (r : Row)
    (hdh : 0 < g.dh)
    (hf0 : 0 < fval g.f0num g.f0den) (hf0d : 0 < g.f0den)
    (hf1 : 0 < fval g.f1num g.f1den) (hf1d : 0 < g.f1den)
    (hf2 : 0 < fval g.f2num g.f2den) (hf2d : 0 < g.f2den)
    (hok : rowOK g r = true)
    (T t0 t1 t2 t3 eps pert : Rat)
    (hT : 1 ≤ T) (ht3 : t3 = 1/T)
    (h0lo : fval g.f0num g.f0den / T ≤ t0) (h0hi : t0 < 1/2)
    (h1lo : fval g.f1num g.f1den / T ≤ t1) (h1hi : t1 < 1/2)
    (h2lo : fval g.f2num g.f2den / T ≤ t2) (h2hi : t2 < 1/2)
    (heps0 : 0 ≤ eps) (hepsE : eps ≤ 1/power 260)
    (hpert : -(Pval g r * eps / T) ≤ pert) :
    0 < rowCorr r t0 t1 t2 t3 + pert := by
  have hok' := hok
  unfold rowOK at hok'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
  have hsens : 0 ≤ r.sens := hok'.1.1
  have hTp : 0 < T := by grind
  obtain ⟨b0, u0⟩ := box_unit T _ t0 hT hf0 h0lo h0hi
  obtain ⟨b1, u1⟩ := box_unit T _ t1 hT hf1 h1lo h1hi
  obtain ⟨b2, u2⟩ := box_unit T _ t2 hT hf2 h2lo h2hi
  obtain ⟨p3, u3⟩ := guard_unit T t3 hT ht3
  have b3 : 0 ≤ t3 := Rat.le_of_lt p3
  have hpt := pertThreshold_rat
  apply good_pos g r T t0 t1 t2 t3 eps pert hTp heps0 hepsE (Pval_nonneg g r hdh hsens) hpert
  unfold rowOK okA okB okCneg okDpos at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨_, hm⟩, hcase⟩ := hok
  have hmR : 0 ≤ ((mval r : Int) : Rat) := by exact_mod_cast hm
  have hge := rowCorr_ge_mval r t0 t1 t2 t3 b0 u0 b1 u1 b2 u2 b3 u3
  obtain ⟨g0, g1, g2, g3⟩ := rowCorr_ge_term r t0 t1 t2 t3 hmR b0 u0 b1 u1 b2 u2 b3 u3
  -- generic conversion of an integer threshold check
  have conv : ∀ (X : Int) (K : Rat), (pint g r : Int) < pertThreshold * X →
      ((X:Int):Rat) = K → Pval g r ≤ power 259 * K := by
    intro X K hX hXK
    apply pval_of_int
    have hc : ((pint g r : Int):Rat) < ((pertThreshold:Int):Rat) * ((X:Int):Rat) := by
      exact_mod_cast hX
    rw [hpt, hXK] at hc
    exact Rat.le_of_lt hc
  rcases hcase with ((((((hA | hB) | hC0) | hC1) | hC2) | hD0) | hD1) | hD2
  · -- case (a): K = m
    obtain ⟨h1, h2⟩ := hA
    have h1R : (1:Rat) ≤ ((mval r : Int):Rat) := by exact_mod_cast h1
    refine ⟨((mval r : Int):Rat), by grind, ?_, conv _ _ h2 rfl⟩
    exact Rat.le_trans (div_le_self_core _ T hmR hT) hge
  · -- case (b): K = c3
    obtain ⟨h1, h2⟩ := hB
    have h1R : (1:Rat) ≤ (r.c3:Rat) := by exact_mod_cast h1
    refine ⟨(r.c3:Rat), by grind, ?_, conv _ _ h2 rfl⟩
    have ht := term_of_nonneg r.c3 t3 (by omega)
    have hdiv : (r.c3:Rat) / T = (r.c3:Rat) * t3 := by subst ht3; grind
    rw [hdiv, ← ht]; exact g3
  · exact caseC_good g r _ T r.c0 t0 hT hC0.1 h0hi g0 hC0.2
  · exact caseC_good g r _ T r.c1 t1 hT hC1.1 h1hi g1 hC1.2
  · exact caseC_good g r _ T r.c2 t2 hT hC2.1 h2hi g2 hC2.2
  · exact caseD_good g r _ T r.c0 g.f0num g.f0den t0 hT hD0.1 hf0d hf0 h0lo g0 hD0.2
  · exact caseD_good g r _ T r.c1 g.f1num g.f1den t1 hT hD1.1 hf1d hf1 h1lo g1 hD1.2
  · exact caseD_good g r _ T r.c2 g.f2num g.f2den t2 hT hD2.1 hf2d hf2 h2lo g2 hD2.2

/-- Soundness of the block checker: every row of an accepted block is strictly
positive uniformly over the relief box and every admissible perturbation. -/
theorem checkRows_sound (g : Globals) (rs : List Row)
    (hdh : 0 < g.dh)
    (hf0 : 0 < fval g.f0num g.f0den) (hf0d : 0 < g.f0den)
    (hf1 : 0 < fval g.f1num g.f1den) (hf1d : 0 < g.f1den)
    (hf2 : 0 < fval g.f2num g.f2den) (hf2d : 0 < g.f2den)
    (hok : checkRows g rs = true) :
    ∀ r, r ∈ rs →
    ∀ (T t0 t1 t2 t3 eps pert : Rat),
      1 ≤ T → t3 = 1/T →
      fval g.f0num g.f0den / T ≤ t0 → t0 < 1/2 →
      fval g.f1num g.f1den / T ≤ t1 → t1 < 1/2 →
      fval g.f2num g.f2den / T ≤ t2 → t2 < 1/2 →
      0 ≤ eps → eps ≤ 1/power 260 →
      -(Pval g r * eps / T) ≤ pert →
      0 < rowCorr r t0 t1 t2 t3 + pert := by
  intro r hr T t0 t1 t2 t3 eps pert hT ht3 a0 b0 a1 b1 a2 b2 he0 he1 hp
  have hrow : rowOK g r = true := List.all_eq_true.mp hok r hr
  exact rowOK_sound g r hdh hf0 hf0d hf1 hf1d hf2 hf2d hrow T t0 t1 t2 t3 eps pert
    hT ht3 a0 b0 a1 b1 a2 b2 he0 he1 hp

end ConvexUnfolding.SectionG.RowChecker
