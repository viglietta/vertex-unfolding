module

public import Init

/-!
# The actual integer squeeze schedule

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

This is a literal natural-number port of the reference program. All scheduling
inequalities are proved for every input, not checked on numerical fixtures.
The geometric meanings of the supplied analytic and coordinate exponents are
separate obligations: this file does not assert those meanings as fields.
-/

@[expose] public section

namespace ConvexUnfolding.SectionB.FiniteSchedule

/-- Python `int.bit_length` on natural numbers, including zero. -/
def bitLength (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

def reliefExponent (H : Nat) : Nat := 2 * H + 12
def rowGapExponent (H : Nat) : Nat := H + 272 * reliefExponent H + 1
def compressionBits (H : Nat) : Nat := rowGapExponent H + 64
def virtualGapExponent (H : Nat) : Nat := rowGapExponent H + H + 2 * 917 + 20

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Exact source parameters, with the current 136 reliefs and degree 272. -/
theorem source_parameters (H : Nat) :
    reliefExponent H = 2 * H + 12 ∧
    rowGapExponent H = 545 * H + 3265 ∧
    compressionBits H = 545 * H + 3329 ∧
    virtualGapExponent H = 546 * H + 5119 := by
  simp only [reliefExponent, rowGapExponent, compressionBits, virtualGapExponent]
  exact ⟨True.intro, by omega, by omega, by omega⟩

/-- This exponent loss leaves 650 bits after the nominal gap. -/
theorem source_error_reserve (H : Nat) :
    586 + compressionBits H = rowGapExponent H + 650 := by
  unfold compressionBits
  omega

/-- Natural-number ceiling division is sufficient for every denominator used. -/
theorem twice_ceilDiv (a : Nat) : a ≤ 2 * ceilDiv a 2 := by
  unfold ceilDiv
  omega

theorem three_times_ceilDiv (a : Nat) : a ≤ 3 * ceilDiv a 3 := by
  unfold ceilDiv
  omega

theorem four_times_ceilDiv (a : Nat) : a ≤ 4 * ceilDiv a 4 := by
  unfold ceilDiv
  omega

/-- Actual numerical inputs, with `Bg` already chosen by the caller or default. -/
structure Inputs where
  N : Nat
  T : Nat
  H : Nat
  A : Nat
  A0 : Nat
  Cv : Nat
  Bg : Nat
  marginLossBits : Nat := 2
  Cp : Option Nat := none
  deriving Repr, DecidableEq

/-- Python's optional projected-coordinate improvement of the denominator bound. -/
def denominatorBits (p : Inputs) : Nat :=
  let d := 917 + bitLength p.N + bitLength p.T + compressionBits p.H
  match p.Cp with
  | none => d
  | some Cp => max d (3 * Cp)

def determinantBits (p : Inputs) : Nat :=
  100 + 4 * bitLength (1799 + 2 * p.N) + 10 * denominatorBits p

def referenceRequirement (p : Inputs) : Nat :=
  65550 + 917 + 4 * bitLength p.N + 2 * bitLength p.T +
    8 * compressionBits p.H + p.marginLossBits

def rootRequirement (p : Inputs) : Nat :=
  ceilDiv (rowGapExponent p.H + 91 + 4 * bitLength p.N) 2

def virtualRequirement (p : Inputs) : Nat :=
  ceilDiv (virtualGapExponent p.H + 91 + 4 * bitLength p.N) 2

def guardRequirement (p : Inputs) : Nat :=
  65550 + 16 * p.Bg + 40 * p.Cv + bitLength p.T

def domainRequirement (p : Inputs) : Nat := ceilDiv p.A0 2

def neighborhoodRequirement (p : Inputs) : Nat :=
  ceilDiv (p.A + 24 + 4 * denominatorBits p) 4

def gammaExponent (p : Inputs) : Nat :=
  2400 + 4 * compressionBits p.H + p.marginLossBits

def determinantRequirement (p : Inputs) : Nat :=
  ceilDiv (p.A + determinantBits p + gammaExponent p + 1 +
    bitLength p.N + 2 * bitLength p.T) 2

def supportRequirement (p : Inputs) : Nat :=
  ceilDiv (p.A + 12 * p.Cv + 21) 3

/-- All eight actual requirements of `build_schedule`, in its original order. -/
def requirements (p : Inputs) : List Nat :=
  [referenceRequirement p, rootRequirement p, virtualRequirement p,
    guardRequirement p, domainRequirement p, neighborhoodRequirement p,
    determinantRequirement p, supportRequirement p]

/-- A nested maximum equals Python's maximum over the eight requirements. -/
def squeezePower (p : Inputs) : Nat :=
  max (referenceRequirement p) (max (rootRequirement p) (max (virtualRequirement p)
    (max (guardRequirement p) (max (domainRequirement p)
      (max (neighborhoodRequirement p) (max (determinantRequirement p)
        (supportRequirement p)))))))

/-- All original numerical requirements are satisfied by the chosen maximum. -/
theorem every_requirement (p : Inputs) (r : Nat) (hr : r ∈ requirements p) :
    r ≤ squeezePower p := by
  simp only [requirements, List.mem_cons, List.not_mem_nil, or_false] at hr
  unfold squeezePower
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;> subst r <;> omega

/-- The compressed inherited reference threshold includes both generic rows. -/
theorem reference_dominates_generic (p : Inputs) :
    rootRequirement p ≤ referenceRequirement p ∧
    virtualRequirement p ≤ referenceRequirement p := by
  unfold rootRequirement virtualRequirement referenceRequirement ceilDiv
    virtualGapExponent compressionBits rowGapExponent reliefExponent
  omega

/-- Source error is below the nominal row reserve, independent of N and T. -/
theorem source_and_gamma_reserves (p : Inputs) :
    rowGapExponent p.H + 2 ≤ 586 + compressionBits p.H ∧
    rowGapExponent p.H + 2 ≤
      gammaExponent p + bitLength p.N + 2 * bitLength p.T := by
  unfold gammaExponent compressionBits
  omega

/-- The four integer implications asserted by the original Python schedule. -/
theorem squeeze_constraints (p : Inputs) :
    p.A0 ≤ 2 * squeezePower p ∧
    p.A + 24 + 4 * denominatorBits p ≤ 4 * squeezePower p ∧
    p.A + determinantBits p + gammaExponent p + 1 +
      bitLength p.N + 2 * bitLength p.T ≤ 2 * squeezePower p ∧
    p.A + 12 * p.Cv + 21 ≤ 3 * squeezePower p := by
  have hd := every_requirement p (domainRequirement p) (by simp [requirements])
  have hn := every_requirement p (neighborhoodRequirement p) (by simp [requirements])
  have ht := every_requirement p (determinantRequirement p) (by simp [requirements])
  have hs := every_requirement p (supportRequirement p) (by simp [requirements])
  have hd' := twice_ceilDiv p.A0
  have hn' := four_times_ceilDiv (p.A + 24 + 4 * denominatorBits p)
  have ht' := twice_ceilDiv (p.A + determinantBits p + gammaExponent p + 1 +
    bitLength p.N + 2 * bitLength p.T)
  have hs' := three_times_ceilDiv (p.A + 12 * p.Cv + 21)
  unfold domainRequirement at hd
  unfold neighborhoodRequirement at hn
  unfold determinantRequirement at ht
  unfold supportRequirement at hs
  omega

/-- Exact reduction-wrapper convention, with two bits of margin loss. -/
theorem wrapper_gamma (p : Inputs) (h : p.marginLossBits = 2) :
    gammaExponent p = 2402 + 4 * compressionBits p.H := by
  unfold gammaExponent
  omega

/-- The reference threshold alone ensures a positive squeeze exponent. -/
theorem squeeze_positive (p : Inputs) : 0 < squeezePower p := by
  have h := every_requirement p (referenceRequirement p) (by simp [requirements])
  unfold referenceRequirement at h
  omega

/-- The optional projected-coordinate bound is actually honored. -/
theorem denominator_projected (p : Inputs) (Cp : Nat) (h : p.Cp = some Cp) :
    3 * Cp ≤ denominatorBits p := by
  simp only [denominatorBits, h]
  exact Nat.le_max_right _ _

/-- Defaults used by the actual wrapper, with no geometric correctness oracle. -/
def withDefaults (N T H A A0 Cv : Nat) (Cp : Option Nat := none) : Inputs :=
  ⟨N, T, H, A, A0, Cv, 16 * Cv + 16, 2, Cp⟩

theorem default_guardRequirement (N T H A A0 Cv : Nat) (Cp : Option Nat) :
    guardRequirement (withDefaults N T H A A0 Cv Cp) =
      65806 + 296 * Cv + bitLength T := by
  simp only [guardRequirement, withDefaults]
  omega

end ConvexUnfolding.SectionB.FiniteSchedule
