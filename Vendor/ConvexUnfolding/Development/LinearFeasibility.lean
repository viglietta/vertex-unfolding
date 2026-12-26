module

public import Init

/-!
# Exact strict affine feasibility over an ordered field

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Finite strict affine systems are eliminated by the ordinary
Fourier–Motzkin construction. The semantics quantifies over genuine field
elements; it is independent of the arithmetic decision procedure.
-/

@[expose] public section

namespace ConvexUnfolding.LinearFeasibility

open Lean.Grind Std

attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- A strict one-variable affine inequality has semantics `0 < a*x+c`. -/
structure One (K : Type u) where
  a : K
  c : K

/-- A strict two-variable affine inequality has semantics `0 < a*x+b*y+c`. -/
structure Two (K : Type u) where
  a : K
  b : K
  c : K

/-- Evaluation of a one-variable affine expression. -/
def eval1 {R : Type v} [Ring R] (q : One R) (x : R) : R := q.a*x + q.c

/-- Evaluation of a two-variable affine expression. -/
def eval2 {R : Type v} [Ring R] (q : Two R) (x y : R) : R := q.a*x + q.b*y + q.c

/-- Semantic feasibility for a finite one-variable strict affine system. -/
def Feasible1 (qs : List (One K)) : Prop := ∃ x : K, ∀ q ∈ qs, 0 < eval1 q x

/-- Semantic feasibility for a finite two-variable strict affine system. -/
def Feasible2 (qs : List (Two K)) : Prop := ∃ x y : K, ∀ q ∈ qs, 0 < eval2 q x y

/-- A finite nonempty list has an attained upper bound. -/
theorem finite_maximum (a : K) (xs : List K) :
    ∃ m : K, m ∈ a::xs ∧ ∀ x ∈ a::xs, x ≤ m := by
  induction xs generalizing a with
  | nil => exact ⟨a, by simp, by intro x hx; simp at hx; subst x; grind⟩
  | cons b xs ih =>
    obtain ⟨m, hm, hmax⟩ := ih b
    by_cases h : a ≤ m
    · refine ⟨m, List.mem_cons.mpr (Or.inr hm), ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · exact hmax x hx
    · refine ⟨a, by simp, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · grind
      · have := hmax x hx
        grind

/-- A finite nonempty list has an attained lower bound. -/
theorem finite_minimum (a : K) (xs : List K) :
    ∃ m : K, m ∈ a::xs ∧ ∀ x ∈ a::xs, m ≤ x := by
  induction xs generalizing a with
  | nil => exact ⟨a, by simp, by intro x hx; simp at hx; subst x; grind⟩
  | cons b xs ih =>
    obtain ⟨m, hm, hmin⟩ := ih b
    by_cases h : m ≤ a
    · refine ⟨m, List.mem_cons.mpr (Or.inr hm), ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · exact hmin x hx
    · refine ⟨a, by simp, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · grind
      · have := hmin x hx
        grind

/-- The midpoint lies strictly between two distinct ordered endpoints. -/
theorem midpoint_between (a b : K) (h : a < b) :
    a < (a+b)/2 ∧ (a+b)/2 < b := by
  have h2 : (2 : K) ≠ 0 := by grind
  have he : ((a+b)/2)*2 = a+b := Field.div_mul_cancel h2
  grind

/-- Finite compatible strict lower and upper bounds admit a common point. -/
theorem finite_between (lower upper : List K)
    (h : ∀ a ∈ lower, ∀ b ∈ upper, a < b) :
    ∃ x : K, (∀ a ∈ lower, a < x) ∧ (∀ b ∈ upper, x < b) := by
  cases lower with
  | nil =>
    cases upper with
    | nil => exact ⟨0, by simp⟩
    | cons b bs =>
      obtain ⟨m, _, hm⟩ := finite_minimum b bs
      refine ⟨m-1, by simp, ?_⟩
      intro b hb
      have := hm b hb
      grind
  | cons a as =>
    obtain ⟨m, hmem, hm⟩ := finite_maximum a as
    cases upper with
    | nil =>
      refine ⟨m+1, ?_, by simp⟩
      intro a ha
      have := hm a ha
      grind
    | cons b bs =>
      obtain ⟨n, hnmem, hn⟩ := finite_minimum b bs
      have hmn := h m hmem n hnmem
      obtain ⟨hleft, hright⟩ := midpoint_between m n hmn
      refine ⟨(m+n)/2, ?_, ?_⟩
      · intro a ha
        have := hm a ha
        grind
      · intro b hb
        have := hn b hb
        grind

/-- Positive coefficients give strict lower bounds. -/
theorem positive_coefficient (a c x : K) (ha : 0 < a) :
    0 < a*x+c ↔ -c/a < x := by
  rw [Field.div_eq_mul_inv, Field.IsOrdered.mul_inv_lt_iff_lt_mul (-c) x ha]
  grind

/-- Negative coefficients give strict upper bounds. -/
theorem negative_coefficient (a c x : K) (ha : a < 0) :
    0 < a*x+c ↔ x < -c/a := by
  rw [Field.div_eq_mul_inv, Field.IsOrdered.lt_mul_inv_iff_lt_mul_of_neg x (-c) ha]
  grind

/-- Cross multiplication of a lower and upper bound uses no square roots. -/
theorem lower_upper_compatible (a c b d : K) (ha : 0 < a) (hb : b < 0) :
    0 < a*d-b*c ↔ -c/a < -d/b := by
  have hne : a ≠ 0 := by grind
  have hid : b*(-c/a)+d = (a*d-b*c)/a := by grind
  have hiff := negative_coefficient b d (-c/a) hb
  rw [hid] at hiff
  have hpos : 0 < (a*d-b*c)/a ↔ 0 < a*d-b*c := by
    rw [Field.div_eq_mul_inv]
    have hx := Field.IsOrdered.lt_mul_inv_iff_mul_lt (0 : K) (a*d-b*c) ha
    simpa [Semiring.zero_mul] using hx
  exact hpos.symm.trans hiff

/-- The exact compatibility conditions left after eliminating one variable. -/
def Compatible (qs : List (One K)) : Prop :=
  (∀ q ∈ qs, q.a=0 → 0<q.c) ∧
  (∀ p ∈ qs, ∀ n ∈ qs, 0<p.a → n.a<0 → 0<p.a*n.c-n.a*p.c)

/-- Any satisfying point makes every zero-coefficient and lower/upper pair compatible. -/
theorem feasible_implies_compatible (qs : List (One K)) (h : Feasible1 qs) : Compatible qs := by
  obtain ⟨x, hx⟩ := h
  constructor
  · intro q hq hz
    have := hx q hq
    unfold eval1 at this
    simpa [hz, Semiring.zero_mul, AddCommMonoid.zero_add] using this
  · intro p hp n hn hpa hna
    have hlo := (positive_coefficient p.a p.c x hpa).mp (hx p hp)
    have hhi := (negative_coefficient n.a n.c x hna).mp (hx n hn)
    apply (lower_upper_compatible p.a p.c n.a n.c hpa hna).mpr
    grind

variable [DecidableLT K]

/-- The finite list of strict lower bounds of a one-variable system. -/
def lowerBounds (qs : List (One K)) : List K :=
  (qs.filter fun q => decide (0<q.a)).map fun q => -q.c/q.a

/-- The finite list of strict upper bounds of a one-variable system. -/
def upperBounds (qs : List (One K)) : List K :=
  (qs.filter fun q => decide (q.a<0)).map fun q => -q.c/q.a

/-- A listed lower bound comes from a positive coefficient. -/
theorem mem_lowerBounds (qs : List (One K)) (x : K) :
    x ∈ lowerBounds qs ↔ ∃ q ∈ qs, 0<q.a ∧ -q.c/q.a=x := by
  simp [lowerBounds, List.mem_map, List.mem_filter, and_assoc]

/-- A listed upper bound comes from a negative coefficient. -/
theorem mem_upperBounds (qs : List (One K)) (x : K) :
    x ∈ upperBounds qs ↔ ∃ q ∈ qs, q.a<0 ∧ -q.c/q.a=x := by
  simp [upperBounds, List.mem_map, List.mem_filter, and_assoc]

/-- Compatible finite strict bounds suffice for a genuine field-valued solution. -/
theorem compatible_implies_feasible (qs : List (One K)) (h : Compatible qs) : Feasible1 qs := by
  obtain ⟨hz, hpairs⟩ := h
  have hbounds : ∀ a ∈ lowerBounds qs, ∀ b ∈ upperBounds qs, a<b := by
    intro a ha b hb
    obtain ⟨p, hp, hpa, rfl⟩ := (mem_lowerBounds qs a).mp ha
    obtain ⟨n, hn, hna, rfl⟩ := (mem_upperBounds qs b).mp hb
    exact (lower_upper_compatible p.a p.c n.a n.c hpa hna).mp (hpairs p hp n hn hpa hna)
  obtain ⟨x, hlo, hhi⟩ := finite_between (lowerBounds qs) (upperBounds qs) hbounds
  refine ⟨x, ?_⟩
  intro q hq
  rcases LinearOrder.trichotomy q.a 0 with hn | he | hp
  · apply (negative_coefficient q.a q.c x hn).mpr
    exact hhi _ ((mem_upperBounds qs _).mpr ⟨q, hq, hn, rfl⟩)
  · have := hz q hq he
    simpa [eval1, he, Semiring.zero_mul, AddCommMonoid.zero_add] using this
  · apply (positive_coefficient q.a q.c x hp).mpr
    exact hlo _ ((mem_lowerBounds qs _).mpr ⟨q, hq, hp, rfl⟩)

/-- One-variable Fourier–Motzkin elimination is an exact semantic equivalence. -/
theorem feasible_iff_compatible (qs : List (One K)) : Feasible1 qs ↔ Compatible qs :=
  ⟨feasible_implies_compatible qs, compatible_implies_feasible qs⟩

variable [DecidableEq K]

/-- A computable one-variable feasibility test. It uses order and ring operations only. -/
def check1 {R : Type v} [Ring R] [LT R] [DecidableLT R] [DecidableEq R]
    (qs : List (One R)) : Bool :=
  (qs.all fun q => decide (q.a=0 → 0<q.c)) &&
  (qs.all fun p => qs.all fun n => decide (0<p.a → n.a<0 → 0<p.a*n.c-n.a*p.c))

/-- The Boolean one-variable test implements the exact compatibility conditions. -/
theorem check1_iff_compatible (qs : List (One K)) : check1 qs = true ↔ Compatible qs := by
  simp only [check1, Compatible, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

/-- The executable test agrees with actual one-variable semantic feasibility. -/
theorem check1_correct (qs : List (One K)) : check1 qs = true ↔ Feasible1 qs :=
  (check1_iff_compatible qs).trans (feasible_iff_compatible qs).symm

/-- Substitution of a second-coordinate value leaves a one-variable expression. -/
def atY {R : Type v} [Ring R] (q : Two R) (y : R) : One R := ⟨q.a, q.b*y+q.c⟩

/-- Projection of a constraint with zero first-coordinate coefficient. -/
def project (q : Two K) : One K := ⟨q.b, q.c⟩

/-- Eliminating a positive/negative pair cancels the first-coordinate coefficient. -/
def combine {R : Type v} [Ring R] (p n : Two R) : One R :=
  ⟨p.a*n.b-n.a*p.b, p.a*n.c-n.a*p.c⟩

/-- First-coordinate Fourier–Motzkin elimination of a finite strict system. -/
def eliminate {R : Type v} [Ring R] [LT R] [DecidableLT R] [DecidableEq R]
    (qs : List (Two R)) : List (One R) :=
  ((qs.filter fun q => decide (q.a=0)).map project) ++
  ((qs.filter fun p => decide (0<p.a)).flatMap fun p =>
    (qs.filter fun n => decide (n.a<0)).map (combine p))

/-- The pair expression is precisely the cross-multiplied lower/upper constraint. -/
theorem eval_combine (p n : Two K) (y : K) :
    eval1 (combine p n) y = p.a*(n.b*y+n.c)-n.a*(p.b*y+p.c) := by
  unfold eval1 combine
  grind

/-- Substitution preserves evaluation. -/
theorem eval_atY (q : Two K) (x y : K) : eval1 (atY q y) x = eval2 q x y := by
  unfold eval1 eval2 atY
  grind

/-- Fixed-second-coordinate semantics agrees with the substituted constraint list. -/
theorem fixed_y_semantics (qs : List (Two K)) (y : K) :
    Feasible1 (qs.map fun q => atY q y) ↔ ∃ x : K, ∀ q ∈ qs, 0<eval2 q x y := by
  simp only [Feasible1, List.forall_mem_map, eval_atY]

/-- The generated projection list expresses exactly the zero and opposite-sign conditions. -/
theorem eliminated_conditions (qs : List (Two K)) (y : K) :
    (∀ q ∈ eliminate qs, 0<eval1 q y) ↔
      Compatible (qs.map fun q => atY q y) := by
  simp only [eliminate, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_flatMap, List.mem_filter, decide_eq_true_eq, and_imp,
    Compatible, project, eval1, combine, atY]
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

/-- Elimination is exact for each fixed second coordinate. -/
theorem eliminate_fixed_y (qs : List (Two K)) (y : K) :
    (∃ x : K, ∀ q ∈ qs, 0<eval2 q x y) ↔ ∀ q ∈ eliminate qs, 0<eval1 q y :=
  (fixed_y_semantics qs y).symm.trans
    ((feasible_iff_compatible _).trans (eliminated_conditions qs y).symm)

/-- First-coordinate elimination preserves actual two-variable feasibility. -/
theorem feasible2_iff_eliminate (qs : List (Two K)) :
    Feasible2 qs ↔ Feasible1 (eliminate qs) := by
  constructor
  · intro ⟨x, y, h⟩
    exact ⟨y, (eliminate_fixed_y qs y).mp ⟨x, h⟩⟩
  · intro ⟨y, h⟩
    obtain ⟨x, hx⟩ := (eliminate_fixed_y qs y).mpr h
    exact ⟨x, y, hx⟩

/-- An executable two-variable strict affine feasibility test. -/
def check2 {R : Type v} [Ring R] [LT R] [DecidableLT R] [DecidableEq R]
    (qs : List (Two R)) : Bool := check1 (eliminate qs)

/-- Two rounds of elimination decide semantic feasibility over the given ordered field. -/
theorem check2_correct (qs : List (Two K)) : check2 qs = true ↔ Feasible2 qs :=
  (check1_correct (eliminate qs)).trans (feasible2_iff_eliminate qs).symm

end ConvexUnfolding.LinearFeasibility
