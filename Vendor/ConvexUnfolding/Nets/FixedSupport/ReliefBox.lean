module

public import ConvexUnfolding.Polyhedron.Generator.FixedGuardConstruction
public import ConvexUnfolding.Polyhedron.DyadicBounds

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The relief box of Theorem A over the inherited Lean relief schedule

The inherited Lean fixed geometry takes one rational relief per fixed birth,
`relief : Nat → Rat`, and the inherited schedule
`FixedGuardConstruction.literalReliefs upper lower epsilon parameter b0 b1 b2`
fixes how the 887 births use it: births `k < 272` (guards 0-3) get
`upper * (templateRelief + correction)`, births `272 ≤ k < 884` get
`-lower * templateRelief`, the correction `epsilon * parameter^(k+1)` is present
exactly for the two active guards (`k < 136`), and births 884, 885, 886 get the
three baseline reliefs.

This module defines the box of Theorem A of
the design notes on that schedule:
`upper = 2^-768 / T`, `lower = 2^-800 / T`, baseline relief `i` equal to
`t_i * 2^-350`, with `T ≥ 1`, `f_i / T ≤ t_i < 1/2`, `0 ≤ ε ≤ 2^-260`,
`0 ≤ ξ ≤ 1`, and proves the exact per-birth decomposition
`relief k = t3 * guardUnit k + Σ t_i * baseUnit i k + (t3 / 2^768) * ε * pertUnit ξ k`
with `t3 = 1/T`.

Proved: the definitions and the decomposition `boxRelief_decomp`, and the
bounds `0 ≤ pertUnit ξ k ≤ pertUnit 1 k` for `0 ≤ ξ ≤ 1`.
The constants `f_i` are parameters.
-/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.FixedGuardConstruction

/-- The inherited template relief used at birth `k` (slot `k % 68`). -/
def templateAt (k : Nat) : Rat := templateReliefs[k%68]?.getD 0

/-- Coefficient of `t3 = 1/T` in the relief of birth `k`. -/
def guardUnit (k : Nat) : Rat :=
  if k<884 then (if k/68<4 then templateAt k/power 768 else -(templateAt k/power 800)) else 0

/-- Coefficient of `t_i` in the relief of birth `k`. -/
def baseUnit (i k : Nat) : Rat :=
  if k<884 then 0
  else if k=884 then (if i=0 then 1/power 350 else 0)
  else if k=885 then (if i=1 then 1/power 350 else 0)
  else (if i=2 then 1/power 350 else 0)

/-- The active-guard perturbation profile `ξ^(k+1)` on the first 136 births. -/
def pertUnit (xi : Rat) (k : Nat) : Rat :=
  if k<884 then (if k/68<2 then xi^(k+1) else 0) else 0

/-- The relief of the box point `(t3, t0, t1, t2, ε, ξ)` on the inherited schedule. -/
def boxRelief (t3 t0 t1 t2 eps xi : Rat) : Nat → Rat :=
  literalReliefs (t3/power 768) (t3/power 800) eps xi
    (t0/power 350) (t1/power 350) (t2/power 350)

/-- The relief box of Theorem A (with the actual relief equal to `boxRelief`). -/
def InReliefBox (f0 f1 f2 : Rat) (relief : Nat → Rat) (T t0 t1 t2 eps xi : Rat) : Prop :=
  1≤T ∧ f0/T≤t0 ∧ t0<1/2 ∧ f1/T≤t1 ∧ t1<1/2 ∧ f2/T≤t2 ∧ t2<1/2 ∧
  0≤eps ∧ eps≤1/power 260 ∧ 0≤xi ∧ xi≤1 ∧ relief=boxRelief (1/T) t0 t1 t2 eps xi

/-- Exact per-birth decomposition of every box relief (Lemma 1, relief level). -/
theorem boxRelief_decomp (t3 t0 t1 t2 eps xi : Rat) (k : Nat) :
    boxRelief t3 t0 t1 t2 eps xi k =
      t3*guardUnit k + t0*baseUnit 0 k + t1*baseUnit 1 k + t2*baseUnit 2 k +
        (t3/power 768)*eps*pertUnit xi k := by
  unfold boxRelief literalReliefs guardUnit baseUnit pertUnit templateAt
  dsimp only
  generalize templateReliefs[k%68]?.getD 0 = th
  generalize power 768 = A
  generalize power 800 = B
  generalize power 350 = C
  by_cases hk : k<884
  · by_cases h2 : k/68<2
    · have h4 : k/68<4 := by omega
      simp only [hk, h2, h4, ↓reduceIte]
      grind
    · by_cases h4 : k/68<4
      · simp only [hk, h2, h4, ↓reduceIte]
        grind
      · simp only [hk, h2, h4, ↓reduceIte]
        grind
  · by_cases h884 : k=884
    · simp only [h884, ↓reduceIte]
      grind
    · by_cases h885 : k=885
      · simp only [h885, ↓reduceIte]
        grind
      · simp only [hk, h884, h885, ↓reduceIte]
        grind

/-- `0 ≤ ξ^n ≤ 1` for `0 ≤ ξ ≤ 1`. -/
theorem pow_unit (xi : Rat) (h0 : 0≤xi) (h1 : xi≤1) (n : Nat) : 0≤xi^n ∧ xi^n≤1 := by
  induction n with
  | zero => exact ⟨by rw [Rat.pow_zero]; decide, by rw [Rat.pow_zero]; decide⟩
  | succ m ih =>
    rw [Rat.pow_succ]
    refine ⟨Rat.mul_nonneg ih.1 h0, ?_⟩
    have h := Rat.mul_le_mul_of_nonneg_left h1 ih.1
    grind

theorem one_pow' (n : Nat) : (1:Rat)^n=1 := by
  induction n with
  | zero => exact Rat.pow_zero 1
  | succ m ih => rw [Rat.pow_succ, ih]; exact Rat.mul_one 1

/-- The perturbation profile lies between `0` and its value at `ξ = 1`. -/
theorem pertUnit_bounds (xi : Rat) (h0 : 0≤xi) (h1 : xi≤1) (k : Nat) :
    0≤pertUnit xi k ∧ pertUnit xi k≤pertUnit 1 k := by
  unfold pertUnit
  by_cases hk : k<884
  · by_cases h2 : k/68<2
    · simp only [hk, h2, ↓reduceIte]
      have h := pow_unit xi h0 h1 (k+1)
      rw [one_pow']
      exact h
    · simp only [hk, h2, ↓reduceIte]
      exact ⟨Rat.le_refl, Rat.le_refl⟩
  · simp only [hk, ↓reduceIte]
    exact ⟨Rat.le_refl, Rat.le_refl⟩

end ConvexUnfolding.SectionH.FixedSupport
