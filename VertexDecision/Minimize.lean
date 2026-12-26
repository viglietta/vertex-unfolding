import VertexDecision.Energy
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact

noncomputable section
namespace VertexDecision.RealSystem
open Filter

variable {V : Type} {G : List (Gate V)} {x w : V → ℝ} {t B : ℝ}

theorem squares_nonneg (G : List (Gate V)) (x : V → ℝ) : 0 ≤ sumSquares G x := by
  induction G with
  | nil => simp [sumSquares]
  | cons g G ih => exact add_nonneg (sq_nonneg (residual g x)) ih

theorem squares_zero : sumSquares G x = 0 ↔ Solves G x := by
  have gate (g : Gate V) : residual g x = 0 ↔ g.holds x := by
    cases g <;> simp [residual,Gate.holds,sub_eq_zero]
  induction G with
  | nil => simp [sumSquares,Solves]
  | cons g G ih =>
    have split : Solves (g :: G) x ↔ g.holds x ∧ Solves G x := by simp [Solves]
    have eq : sumSquares (g :: G) x = (residual g x)^2+sumSquares G x := rfl
    simp only [eq,add_eq_zero_iff_of_nonneg (sq_nonneg _) (squares_nonneg G x),
      sq_eq_zero_iff,gate g,ih,split]

theorem squares_continuous (G : List (Gate V)) : Continuous (sumSquares G) := by
  induction G with
  | nil => exact continuous_const
  | cons g G ih =>
    have term : Continuous (residual g) := by
      cases g <;> unfold residual <;> fun_prop
    exact (term.pow 2).add ih

theorem compact_box (B : ℝ) : IsCompact {x : V → ℝ | Bounded x B} := by
  have e : {x : V → ℝ | Bounded x B} = {x | ∀ i, x i ∈ Set.Icc (-B) B} := by
    ext x
    simp [Bounded,abs_le]
  rw [e]
  exact isCompact_pi_infinite (fun _ => isCompact_Icc)

variable [Fintype V]

def IsMinimum (G : List (Gate V)) (x : V → ℝ) (t : ℝ) :=
  ∀ y, energy G x t ≤ energy G y t

theorem moment_nonneg (x : V → ℝ) : 0 ≤ moment x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem coordinate_le (x : V → ℝ) (i : V) : |x i| ≤ moment x + 1 := by
  rcases le_total |x i| 1 with h|h
  · exact h.trans (le_add_of_nonneg_left (moment_nonneg _))
  have top : (x i)^6 ≤ moment x :=
    Finset.single_le_sum (f := fun j => (x j)^6) (fun _ _ => by positivity) (Finset.mem_univ i)
  have low : |x i| ≤ |x i|^6 := le_self_pow₀ h (by decide)
  have eq : |x i|^6 = (x i)^6 := by
    rw [show 6 = 2*3 by decide,pow_mul,pow_mul,sq_abs]
  exact (low.trans_eq eq).trans (top.trans (le_add_of_nonneg_right zero_le_one))

theorem min_on_box (G : List (Gate V)) (tp : 0 < t) (w : V → ℝ) :
    ∃ x, IsMinimum G x t := by
  let B := energy G w t+1
  have inside (y : V → ℝ) (hy : energy G y t ≤ energy G w t) : Bounded y B := by
    intro i
    have low : moment y ≤ energy G y t :=
      le_add_of_nonneg_right (mul_nonneg tp.le (squares_nonneg G y))
    exact (coordinate_le y i).trans (add_le_add_left (low.trans hy) _)
  have hw := inside w le_rfl
  have hm : Continuous (moment (V := V)) := by unfold moment; fun_prop
  have he : Continuous (fun y => energy G y t) :=
    hm.add (continuous_const.mul (squares_continuous G))
  obtain ⟨x,_,minimum⟩ := (compact_box B).exists_isMinOn ⟨w,hw⟩ he.continuousOn
  refine ⟨x,fun y => ?_⟩
  rcases le_total (energy G y t) (energy G w t) with lo|hi
  · exact minimum (inside y lo)
  · exact (minimum hw).trans hi

theorem minimum_exists (_sol : Solves G w) (tp : 0 < t) : ∃ x, IsMinimum G x t :=
  min_on_box G tp w

theorem bounded_solution (sol : Solves G w)
    (large : ∀ᶠ t : ℝ in atTop, ∃ x, IsMinimum G x t ∧ Bounded x B) :
    ∃ x, Solves G x ∧ Bounded x B := by
  obtain ⟨_,v,_,hv⟩ := large.exists
  obtain ⟨y,hy,small⟩ := (compact_box B).exists_isMinOn ⟨v,hv⟩ (squares_continuous G).continuousOn
  refine ⟨y,squares_zero.mp ?_,hy⟩
  by_contra ne
  have pos : 0 < sumSquares G y := lt_of_le_of_ne (squares_nonneg _ _) (Ne.symm ne)
  obtain ⟨t,⟨x,m,b⟩,tp,gt⟩ := (large.and ((eventually_gt_atTop 0).and
    (eventually_gt_atTop (moment w/sumSquares G y)))).exists
  have top := m w
  unfold energy at top
  rw [squares_zero.mpr sol,mul_zero,add_zero] at top
  have h : sumSquares G y ≤ sumSquares G x := small b
  linarith only [top,mul_le_mul_of_nonneg_left h tp.le,(div_lt_iff₀ pos).mp gt,moment_nonneg x]

section
omit [Fintype V]
variable [DecidableEq V]

def move (x : V → ℝ) (i : V) (s : ℝ) (j : V) := x j+s*(if j = i then 1 else 0)

theorem move_zero (x : V → ℝ) (i : V) : move x i 0 = x := by funext j; simp [move]

private theorem coordinate_deriv (x : V → ℝ) (i j : V) :
    HasDerivAt (fun s => move x i s j) (if j = i then 1 else 0) 0 := by
  simpa only [move,zero_add,one_mul] using! (hasDerivAt_const (0:ℝ) (x j)).add
    ((hasDerivAt_id' (0:ℝ)).mul_const (if j = i then 1 else 0))

private theorem residual_deriv (g : Gate V) (x : V → ℝ) (i : V) :
    HasDerivAt (fun s => residual g (move x i s)) («partial» g x i) 0 := by
  cases g with
  | one a => exact (coordinate_deriv x i a).sub_const 1
  | add a b c => exact ((coordinate_deriv x i a).add
      (coordinate_deriv x i b)).sub (coordinate_deriv x i c)
  | mul a b c =>
    simpa only [residual,«partial»,move_zero] using!
      ((coordinate_deriv x i a).mul (coordinate_deriv x i b)).sub (coordinate_deriv x i c)

theorem squares_deriv (G : List (Gate V)) (x : V → ℝ) (i : V) :
    HasDerivAt (fun s => sumSquares G (move x i s)) (gradient G x i) 0 := by
  induction G with
  | nil => exact hasDerivAt_const (0:ℝ) 0
  | cons g G ih =>
    have r : HasDerivAt (fun s => (residual g (move x i s))^2)
        (2*residual g x*«partial» g x i) 0 := by
      simpa [move_zero] using! (residual_deriv g x i).fun_pow 2
    exact r.add ih

end

variable [DecidableEq V]

theorem moment_deriv (x : V → ℝ) (i : V) :
    HasDerivAt (fun s => moment (move x i s)) (6*(x i)^5) 0 := by
  let f := fun j s => (move x i s j)^6
  let df := fun j => if j = i then 6*(x j)^5 else 0
  have each (j : V) : HasDerivAt (f j) (df j) 0 := by
    by_cases e : j = i <;>
      simpa [move_zero,e,f,df] using! (coordinate_deriv x i j).fun_pow 6
  have sum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => each i)
  simpa [moment,f,df] using sum

theorem stationary (h : IsMinimum G x t) (i : V) :
    6*(x i)^5 = -t*gradient G x i := by
  have minimum : IsLocalMin (fun s => energy G (move x i s) t) 0 := by
    apply Eventually.of_forall
    intro s
    change energy G (move x i 0) t ≤ _
    rw [move_zero]
    exact h _
  have diff : HasDerivAt (fun s => energy G (move x i s) t)
      (6*(x i)^5+t*gradient G x i) 0 :=
    (moment_deriv x i).add ((squares_deriv G x i).const_mul t)
  linarith only [minimum.hasDerivAt_eq_zero diff]

end VertexDecision.RealSystem
