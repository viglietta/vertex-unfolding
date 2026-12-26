module

public import ConvexUnfolding.Development.LinearFeasibility

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Exact mixed strict / non-strict affine feasibility in two variables

Module `ConvexUnfolding.Nets.Strong.MixedFeasibility`.

The inherited `LinearFeasibility` decides finite systems of *strict* affine
inequalities. Closed-triangle contact needs non-strict inequalities as well.
Here every constraint carries a strictness flag: `(q, st)` means
`0 ≤ value` and, if `st = true`, `0 < value` (`Holds`).

Proved, over every ordered field `K` (no density or completeness assumption):

* `check1M_correct : check1M qs = true ↔ FeasibleM1 qs` (one variable);
* `check2M_correct : check2M qs = true ↔ FeasibleM2 qs` (two variables, by one
  round of Fourier–Motzkin elimination with strictness `st_p || st_n` on each
  combined pair).

The inherited coefficient records `LinearFeasibility.One`/`Two`, `eval1`,
`eval2`, `atY`, `combine` and the bound lemmas `positive_coefficient`,
`negative_coefficient`, `lower_upper_compatible`, `finite_maximum`,
`finite_minimum` are reused unchanged. Nothing geometric is asserted here.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.MixedFeasibility

open Lean.Grind Std
open ConvexUnfolding.LinearFeasibility

attribute [local instance] Semiring.natCast Ring.intCast

set_option linter.unusedSectionVars false

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- `0 ≤ v`, and `0 < v` when the flag is set. -/
def Holds (st : Bool) (v : K) : Prop := 0 ≤ v ∧ (st = true → 0 < v)

/-- Semantic feasibility of a finite mixed one-variable system. -/
def FeasibleM1 (qs : List (LinearFeasibility.One K × Bool)) : Prop := ∃ x : K, ∀ q ∈ qs, Holds q.2 (eval1 q.1 x)

/-- Semantic feasibility of a finite mixed two-variable system. -/
def FeasibleM2 (qs : List (Two K × Bool)) : Prop :=
  ∃ x y : K, ∀ q ∈ qs, Holds q.2 (eval2 q.1 x y)

theorem holds_of_lt {st : Bool} {v : K} (h : 0 < v) : Holds st v :=
  ⟨by grind, fun _ => h⟩

/-- Non-strict lower bound from a positive coefficient. -/
theorem positive_coefficient_le (a c x : K) (ha : 0 < a) :
    0 ≤ a*x+c ↔ -c/a ≤ x := by
  rw [Field.div_eq_mul_inv]
  have h := Field.IsOrdered.le_mul_inv_iff_mul_le (-x) c ha
  have e : -c*a⁻¹ = -(c*a⁻¹) := by grind
  rw [e]
  constructor
  · intro h1
    have : -x*a ≤ c := by grind
    have := h.mpr this
    grind
  · intro h1
    have : -x ≤ c*a⁻¹ := by grind
    have := h.mp this
    grind

/-- Non-strict upper bound from a negative coefficient. -/
theorem negative_coefficient_le (a c x : K) (ha : a < 0) :
    0 ≤ a*x+c ↔ x ≤ -c/a := by
  rw [Field.div_eq_mul_inv, Field.IsOrdered.le_mul_inv_iff_le_mul_of_neg x (-c) ha]
  grind

/-- Non-strict cross multiplication of a lower and an upper bound. -/
theorem lower_upper_compatible_le (a c b d : K) (ha : 0 < a) (hb : b < 0) :
    0 ≤ a*d-b*c ↔ -c/a ≤ -d/b := by
  have hne : a ≠ 0 := by grind
  have hid : b*(-c/a)+d = (a*d-b*c)/a := by grind
  have hiff := negative_coefficient_le b d (-c/a) hb
  rw [hid] at hiff
  have hpos : 0 ≤ (a*d-b*c)/a ↔ 0 ≤ a*d-b*c := by
    rw [Field.div_eq_mul_inv]
    have hx := Field.IsOrdered.le_mul_inv_iff_mul_le (0 : K) (a*d-b*c) ha
    simpa [Semiring.zero_mul] using hx
  exact hpos.symm.trans hiff

/-- A positive-coefficient constraint as a (possibly strict) lower bound. -/
theorem holds_pos (st : Bool) (a c x : K) (ha : 0 < a) :
    Holds st (a*x+c) ↔ -c/a ≤ x ∧ (st = true → -c/a < x) := by
  unfold Holds
  rw [positive_coefficient_le a c x ha, positive_coefficient a c x ha]

/-- A negative-coefficient constraint as a (possibly strict) upper bound. -/
theorem holds_neg (st : Bool) (a c x : K) (ha : a < 0) :
    Holds st (a*x+c) ↔ x ≤ -c/a ∧ (st = true → x < -c/a) := by
  unfold Holds
  rw [negative_coefficient_le a c x ha, negative_coefficient a c x ha]

/-- The combined pair value as a bound comparison. -/
theorem holds_pair (st : Bool) (a c b d : K) (ha : 0 < a) (hb : b < 0) :
    Holds st (a*d-b*c) ↔ -c/a ≤ -d/b ∧ (st = true → -c/a < -d/b) := by
  unfold Holds
  rw [lower_upper_compatible_le a c b d ha hb, lower_upper_compatible a c b d ha hb]

/-- Exact compatibility conditions of a mixed one-variable system. -/
def CompatibleM (qs : List (LinearFeasibility.One K × Bool)) : Prop :=
  (∀ q ∈ qs, q.1.a=0 → Holds q.2 q.1.c) ∧
  (∀ p ∈ qs, ∀ n ∈ qs, 0<p.1.a → n.1.a<0 → Holds (p.2 || n.2) (p.1.a*n.1.c-n.1.a*p.1.c))

theorem feasible_implies_compatibleM (qs : List (LinearFeasibility.One K × Bool)) (h : FeasibleM1 qs) :
    CompatibleM qs := by
  obtain ⟨x, hx⟩ := h
  constructor
  · intro q hq hz
    have := hx q hq
    unfold eval1 at this
    simpa [hz, Semiring.zero_mul, AddCommMonoid.zero_add] using this
  · intro p hp n hn hpa hna
    have hlo := (holds_pos p.2 p.1.a p.1.c x hpa).mp (hx p hp)
    have hhi := (holds_neg n.2 n.1.a n.1.c x hna).mp (hx n hn)
    apply (holds_pair _ p.1.a p.1.c n.1.a n.1.c hpa hna).mpr
    refine ⟨by grind, ?_⟩
    intro hs
    cases hps : p.2
    · have hn2 : n.2 = true := by simpa [hps] using hs
      have := hhi.2 hn2
      grind
    · have := hlo.2 hps
      grind

/-- Finite mixed lower and upper bounds, pairwise compatible, admit a common point. -/
theorem finite_between_mixed (lower upper : List (K × Bool))
    (h : ∀ l ∈ lower, ∀ u ∈ upper, l.1 ≤ u.1 ∧ ((l.2 || u.2) = true → l.1 < u.1)) :
    ∃ x : K, (∀ l ∈ lower, l.1 ≤ x ∧ (l.2 = true → l.1 < x)) ∧
      (∀ u ∈ upper, x ≤ u.1 ∧ (u.2 = true → x < u.1)) := by
  cases lower with
  | nil =>
    cases upper with
    | nil => exact ⟨0, by simp, by simp⟩
    | cons b bs =>
      obtain ⟨m, _, hm⟩ := finite_minimum b.1 (bs.map Prod.fst)
      refine ⟨m-1, by simp, ?_⟩
      intro u hu
      have : m ≤ u.1 := hm u.1 (by
        rcases List.mem_cons.mp hu with rfl | hu
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hu))
      constructor <;> grind
  | cons a as =>
    obtain ⟨M, hMmem, hM⟩ := finite_maximum a.1 (as.map Prod.fst)
    have hMl : ∀ l ∈ a::as, l.1 ≤ M := by
      intro l hl
      apply hM
      rcases List.mem_cons.mp hl with rfl | hl
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hl)
    obtain ⟨la, hla, hlaM⟩ : ∃ la ∈ a::as, la.1 = M := by
      rcases List.mem_cons.mp hMmem with rfl | hm
      · exact ⟨a, by simp, rfl⟩
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
        exact ⟨l, List.mem_cons_of_mem _ hl, rfl⟩
    cases upper with
    | nil =>
      refine ⟨M+1, ?_, by simp⟩
      intro l hl
      have := hMl l hl
      constructor <;> grind
    | cons b bs =>
      obtain ⟨m, hmmem, hm⟩ := finite_minimum b.1 (bs.map Prod.fst)
      have hmu : ∀ u ∈ b::bs, m ≤ u.1 := by
        intro u hu
        apply hm
        rcases List.mem_cons.mp hu with rfl | hu
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hu)
      obtain ⟨ub, hub, hubm⟩ : ∃ ub ∈ b::bs, ub.1 = m := by
        rcases List.mem_cons.mp hmmem with rfl | hm'
        · exact ⟨b, by simp, rfl⟩
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm'
          exact ⟨u, List.mem_cons_of_mem _ hu, rfl⟩
      have hMm : M ≤ m := by
        have := (h la hla ub hub).1
        rw [hlaM, hubm] at this
        exact this
      rcases (show M < m ∨ M = m by grind) with hlt | heq
      · obtain ⟨h1, h2⟩ := midpoint_between M m hlt
        refine ⟨(M+m)/2, ?_, ?_⟩
        · intro l hl
          have := hMl l hl
          constructor <;> grind
        · intro u hu
          have := hmu u hu
          constructor <;> grind
      · refine ⟨M, ?_, ?_⟩
        · intro l hl
          refine ⟨hMl l hl, ?_⟩
          intro hs
          have hlu := (h l hl ub hub).2 (by simp [hs])
          rw [hubm, ← heq] at hlu
          exact hlu
        · intro u hu
          refine ⟨heq ▸ hmu u hu, ?_⟩
          intro hs
          have hlu := (h la hla u hu).2 (by simp [hs])
          rw [hlaM] at hlu
          exact hlu

variable [DecidableLT K]

/-- Mixed lower bounds of a one-variable system. -/
def lowerBoundsM (qs : List (LinearFeasibility.One K × Bool)) : List (K × Bool) :=
  (qs.filter fun q => decide (0<q.1.a)).map fun q => (-q.1.c/q.1.a, q.2)

/-- Mixed upper bounds of a one-variable system. -/
def upperBoundsM (qs : List (LinearFeasibility.One K × Bool)) : List (K × Bool) :=
  (qs.filter fun q => decide (q.1.a<0)).map fun q => (-q.1.c/q.1.a, q.2)

theorem mem_lowerBoundsM (qs : List (LinearFeasibility.One K × Bool)) (x : K × Bool) :
    x ∈ lowerBoundsM qs ↔ ∃ q ∈ qs, 0<q.1.a ∧ (-q.1.c/q.1.a, q.2)=x := by
  simp [lowerBoundsM, List.mem_map, List.mem_filter, and_assoc]

theorem mem_upperBoundsM (qs : List (LinearFeasibility.One K × Bool)) (x : K × Bool) :
    x ∈ upperBoundsM qs ↔ ∃ q ∈ qs, q.1.a<0 ∧ (-q.1.c/q.1.a, q.2)=x := by
  simp [upperBoundsM, List.mem_map, List.mem_filter, and_assoc]

theorem compatibleM_implies_feasible (qs : List (LinearFeasibility.One K × Bool)) (h : CompatibleM qs) :
    FeasibleM1 qs := by
  obtain ⟨hz, hpairs⟩ := h
  have hbounds : ∀ l ∈ lowerBoundsM qs, ∀ u ∈ upperBoundsM qs,
      l.1 ≤ u.1 ∧ ((l.2 || u.2) = true → l.1 < u.1) := by
    intro l hl u hu
    obtain ⟨p, hp, hpa, rfl⟩ := (mem_lowerBoundsM qs l).mp hl
    obtain ⟨n, hn, hna, rfl⟩ := (mem_upperBoundsM qs u).mp hu
    exact (holds_pair _ p.1.a p.1.c n.1.a n.1.c hpa hna).mp (hpairs p hp n hn hpa hna)
  obtain ⟨x, hlo, hhi⟩ := finite_between_mixed (lowerBoundsM qs) (upperBoundsM qs) hbounds
  refine ⟨x, ?_⟩
  intro q hq
  rcases LinearOrder.trichotomy q.1.a 0 with hn | he | hp
  · apply (holds_neg q.2 q.1.a q.1.c x hn).mpr
    exact hhi _ ((mem_upperBoundsM qs _).mpr ⟨q, hq, hn, rfl⟩)
  · have := hz q hq he
    simpa [eval1, he, Semiring.zero_mul, AddCommMonoid.zero_add] using this
  · apply (holds_pos q.2 q.1.a q.1.c x hp).mpr
    exact hlo _ ((mem_lowerBoundsM qs _).mpr ⟨q, hq, hp, rfl⟩)

theorem feasibleM1_iff_compatible (qs : List (LinearFeasibility.One K × Bool)) : FeasibleM1 qs ↔ CompatibleM qs :=
  ⟨feasible_implies_compatibleM qs, compatibleM_implies_feasible qs⟩

/-- Executable `Holds`. -/
def holdsB {R : Type v} [Ring R] [LE R] [LT R] [DecidableLE R] [DecidableLT R]
    (st : Bool) (v : R) : Bool :=
  decide (0 ≤ v) && (!st || decide (0 < v))

theorem holdsB_correct [DecidableLE K] (st : Bool) (v : K) : holdsB st v = true ↔ Holds st v := by
  unfold holdsB Holds
  cases st <;> simp

variable [DecidableEq K] [DecidableLE K]

/-- A computable mixed one-variable feasibility test. -/
def check1M {R : Type v} [Ring R] [LE R] [LT R] [DecidableLE R] [DecidableLT R] [DecidableEq R]
    (qs : List (LinearFeasibility.One R × Bool)) : Bool :=
  (qs.all fun q => !decide (q.1.a=0) || holdsB q.2 q.1.c) &&
  (qs.all fun p => qs.all fun n => !decide (0<p.1.a) || !decide (n.1.a<0) ||
    holdsB (p.2 || n.2) (p.1.a*n.1.c-n.1.a*p.1.c))

theorem check1M_iff_compatible (qs : List (LinearFeasibility.One K × Bool)) : check1M qs = true ↔ CompatibleM qs := by
  simp only [check1M, CompatibleM, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, holdsB_correct]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun q hq hz => ?_, fun p hp n hn hpa hna => ?_⟩
    · have := h1 q hq
      grind
    · have := h2 p hp n hn
      grind
  · rintro ⟨h1, h2⟩
    refine ⟨fun q hq => ?_, fun p hp n hn => ?_⟩
    · have := h1 q hq
      grind
    · have := h2 p hp n hn
      grind

theorem check1M_correct (qs : List (LinearFeasibility.One K × Bool)) : check1M qs = true ↔ FeasibleM1 qs :=
  (check1M_iff_compatible qs).trans (feasibleM1_iff_compatible qs).symm

/-- First-coordinate elimination of a mixed system. -/
def eliminateM {R : Type v} [Ring R] [LT R] [DecidableLT R] [DecidableEq R]
    (qs : List (Two R × Bool)) : List (LinearFeasibility.One R × Bool) :=
  ((qs.filter fun q => decide (q.1.a=0)).map fun q => (⟨q.1.b, q.1.c⟩, q.2)) ++
  ((qs.filter fun p => decide (0<p.1.a)).flatMap fun p =>
    (qs.filter fun n => decide (n.1.a<0)).map fun n => (combine p.1 n.1, p.2 || n.2))

theorem fixed_y_semanticsM (qs : List (Two K × Bool)) (y : K) :
    FeasibleM1 (qs.map fun q => (atY q.1 y, q.2)) ↔ ∃ x : K, ∀ q ∈ qs, Holds q.2 (eval2 q.1 x y) := by
  simp only [FeasibleM1, List.forall_mem_map, eval_atY]

theorem eliminated_conditionsM (qs : List (Two K × Bool)) (y : K) :
    (∀ q ∈ eliminateM qs, Holds q.2 (eval1 q.1 y)) ↔
      CompatibleM (qs.map fun q => (atY q.1 y, q.2)) := by
  simp only [eliminateM, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_flatMap, List.mem_filter, decide_eq_true_eq, and_imp,
    CompatibleM, eval1, combine, atY]
  have hring (p n : Two K) :
      (p.a*n.b-n.a*p.b)*y+(p.a*n.c-n.a*p.c) =
        p.a*(n.b*y+n.c)-n.a*(p.b*y+p.c) := by grind
  constructor
  · intro ⟨hz, hp⟩
    refine ⟨hz, ?_⟩
    intro p hpm n hnm hpa hna
    have h := hp p hpm hpa n hnm hna
    rw [hring] at h
    exact h
  · intro ⟨hz, hp⟩
    refine ⟨hz, ?_⟩
    intro p hpm hpa n hnm hna
    rw [hring]
    exact hp p hpm n hnm hpa hna

theorem eliminateM_fixed_y (qs : List (Two K × Bool)) (y : K) :
    (∃ x : K, ∀ q ∈ qs, Holds q.2 (eval2 q.1 x y)) ↔ ∀ q ∈ eliminateM qs, Holds q.2 (eval1 q.1 y) :=
  (fixed_y_semanticsM qs y).symm.trans
    ((feasibleM1_iff_compatible _).trans (eliminated_conditionsM qs y).symm)

theorem feasibleM2_iff_eliminate (qs : List (Two K × Bool)) :
    FeasibleM2 qs ↔ FeasibleM1 (eliminateM qs) := by
  constructor
  · intro ⟨x, y, h⟩
    exact ⟨y, (eliminateM_fixed_y qs y).mp ⟨x, h⟩⟩
  · intro ⟨y, h⟩
    obtain ⟨x, hx⟩ := (eliminateM_fixed_y qs y).mpr h
    exact ⟨x, y, hx⟩

/-- An executable mixed two-variable feasibility test. -/
def check2M {R : Type v} [Ring R] [LE R] [LT R] [DecidableLE R] [DecidableLT R] [DecidableEq R]
    (qs : List (Two R × Bool)) : Bool := check1M (eliminateM qs)

/-- Exact decision of mixed two-variable feasibility over any ordered field. -/
theorem check2M_correct (qs : List (Two K × Bool)) : check2M qs = true ↔ FeasibleM2 qs :=
  (check1M_correct (eliminateM qs)).trans (feasibleM2_iff_eliminate qs).symm

end ConvexUnfolding.SectionI.Strong.MixedFeasibility
