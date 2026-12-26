module

public import ConvexUnfolding.Nets.Heights.RowExpansion
public import ConvexUnfolding.Nets.Heights.ReliefSelection
public import ConvexUnfolding.Formula.CNSCounting
public import ConvexUnfolding.Polyhedron.Source.SourceCoefficientHeights

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The coefficient height `H` as a closed-form, input-determined bound

Module `ConvexUnfolding.Nets.Heights.CoeffHeight`,
namespace `ConvexUnfolding.SectionI.Ext`.

## What is defined

* `baseReliefs N T` = Python `ExteriorBlueprint(preliminary).base_reliefs`, written with the
  frozen CON/S relief rule: `(List.range 136).map (Con.relief N T 0)` (the 136 active birth
  reliefs `ρ_U r_j` at parameter `0`); `baseReliefs_eq` shows it is `ρ_U · (template relief)`.
* `scale N T` = Python `upper_guard_relief * normalized_relief_epsilon`
  `= ReliefSelection.upperRelief T * ReliefSelection.reliefEpsilon N T`.
* `pyCoeffHeight rows N T` = Python `stream_coefficient_bound(...)['coefficient_height']` for a
  given stream `rows` of diagonal rows (Python `all_exterior_rows(ExteriorBlueprint(preliminary))`).
  **The row stream itself has no Lean definition** (Python R4a/R4b: flat layout, contacts,
  nominal field, `compile_diagonal_rows`); it is a parameter here.
* `RowLibraryBound T rows`: every row constant has `Height (20·bitlen T + 2^17)` and every
  relief coefficient has `Height 2^13` (`Height B q` = `|num q| ≤ 2^B ∧ den q ≤ 2^B`).
  This is the Lean form of the open constant `C'_H` of the design notes §6 (C2): the prose
  shape is `ht(a_j) ≤ C` input-independent and `ht(c) ≤ 2 log2 D_T + C_ext` with
  `log2 D_T ≤ 9 LT + C_D`. * `closedHeight N T`: the closed form `max(22 LT + 1413865, 16 LT + 12 bitlen(N+1) + 320072) + 1`.
* `coeffHeight x = 528 * |x| + 1413866`: a function of the input
  length only, so that `heightW` is a cheap registered program.

## What is proved (no hypothesis unless stated)

* `coeffHeight_pos`, `coeffHeight_bound` (`c = 528`, `d = 1413866`): the design notes statements.
* `pyCoeffHeight_le_closed`: under `RowLibraryBound`, the Python stream height is at most
  `closedHeight N T`, for every `N`, `T` (this is the per-row expansion bound of
  `RowExpansion.expandCoeff_height` with the exact parameter heights of `ρ_U`, `ε`, the template).
* `closedHeight_le_coeffHeight`: on valid words, `closedHeight (srcN x) (srcT x) ≤ coeffHeight x`
.
* `coeffHeight_dominates`, `expanded_coefficient_height`: under `RowLibraryBound` for the row
  stream of each valid word, `coeffHeight x` dominates the Python height and bounds the
  numerator and denominator of every expanded coefficient of every row by `2^(coeffHeight x)`;
  `expanded_coefficient_bits`: the Python bit size of every such coefficient is `≤ coeffHeight x`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.Interface (W srcN srcT srcN_of_parse srcT_of_parse)
open ConvexUnfolding.SectionI.ReliefSelection (upperRelief lowerRelief reliefEpsilon baselineRelief)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)
open ConvexUnfolding.SectionC.DyadicBounds (power bitLength_upper)
open ConvexUnfolding.SectionC.FixedGuardConstruction (literalReliefs)
open ConvexUnfolding.SectionC.FixedGuardData (templateReliefs)
open ConvexUnfolding.SectionC.SourceCoefficientHeights (height_natCast height_nat_bitLength
  height_power_two)

/-! ## 1. Parameters of the expansion (Python `expand_row(row, base_reliefs, scale)`) -/

/-- Python `blueprint.base_reliefs` of the preliminary blueprint: the 136 active birth reliefs at
parameter `0`, read from the frozen relief rule. -/
def baseReliefs (N T : Nat) : List Rat := (List.range 136).map (Con.relief N T 0)

/-- Python `reference['upper_guard_relief'] * reference['normalized_relief_epsilon']`. -/
def scale (N T : Nat) : Rat := upperRelief T*reliefEpsilon N T

/-- The 136 template reliefs of the two active guards (cells 1 and 5), in birth order. -/
def activeTemplate : List Rat := (List.range 136).map fun j => templateReliefs[j%68]?.getD 0

theorem baseReliefs_eq (N T : Nat) :
    baseReliefs N T=activeTemplate.map fun t => upperRelief T*t := by
  unfold baseReliefs activeTemplate
  rw [List.map_map]
  apply List.map_congr_left
  intro j hj
  have hj' : j<136 := List.mem_range.mp hj
  simp only [Function.comp]
  delta Con.relief literalReliefs
  have h1 : j<884 := by omega
  have h2 : j/68<4 := by omega
  have h3 : j/68<2 := by omega
  have hz : (0:Rat)^(j+1)=0 := by rw [Rat.pow_succ,Rat.mul_zero]
  simp [h1,h2,h3,hz,Rat.add_zero]

set_option exponentiation.threshold 1000 in
/-- The template reliefs have at most 614 bits. -/
theorem templateReliefs_height_check :
    templateReliefs.all (fun q => decide (q.num.natAbs≤2^614 ∧ q.den≤2^614))=true := by
  decide +kernel

set_option exponentiation.threshold 1000 in
theorem templateReliefs_height : ∀ q, q∈templateReliefs → Height 614 q := by
  intro q hq
  have h := List.all_eq_true.mp templateReliefs_height_check q hq
  exact @of_decide_eq_true (q.num.natAbs≤2^614 ∧ q.den≤2^614) _ h

theorem activeTemplate_height : ∀ t, t∈activeTemplate → Height 614 t := by
  intro t ht
  unfold activeTemplate at ht
  simp only [List.mem_map] at ht
  obtain ⟨j,_,rfl⟩ := ht
  cases hq : templateReliefs[j%68]? with
  | none => simpa using height_mono height_zero (Nat.zero_le 614)
  | some q => simpa using templateReliefs_height q (List.mem_of_getElem? hq)

theorem activeTemplate_length : activeTemplate.length=136 := by simp [activeTemplate]

theorem upperRelief_height (T : Nat) : Height (768+bitLength T) (upperRelief T) := by
  unfold upperRelief power
  have h := height_div height_one (height_mul (height_power_two 768) (height_nat_bitLength T))
  exact height_mono h (by omega)

theorem nat_pow4_bound (N T : Nat) :
    (N+1)^4*T^4≤2^(4*bitLength (N+1)+4*bitLength T) := by
  have h1 : (N+1)^4≤(2^bitLength (N+1))^4 := Nat.pow_le_pow_left (bitLength_upper _) 4
  have h2 : T^4≤(2^bitLength T)^4 := Nat.pow_le_pow_left (bitLength_upper _) 4
  rw [← Nat.pow_mul,Nat.mul_comm (bitLength (N+1))] at h1
  rw [← Nat.pow_mul,Nat.mul_comm (bitLength T)] at h2
  rw [Nat.pow_add]
  exact Nat.mul_le_mul h1 h2

theorem reliefEpsilon_height (N T : Nat) :
    Height (100000+4*bitLength (N+1)+4*bitLength T) (reliefEpsilon N T) := by
  unfold reliefEpsilon power
  have h := height_div height_one (height_mul (height_power_two 100000)
    (height_natCast _ _ (nat_pow4_bound N T)))
  exact height_mono h (by omega)

theorem scale_height (N T : Nat) :
    Height (100768+4*bitLength (N+1)+5*bitLength T) (scale N T) := by
  unfold scale
  exact height_mono (height_mul (upperRelief_height T) (reliefEpsilon_height N T)) (by omega)

/-! ## 2. The row-library hypothesis (the open constant `C'_H`) and the closed form -/

/-- Slope of the row-constant height in `bitlen T` (prose: `2·9 = 18`; `20` leaves a margin). -/
def rowConstSlope : Nat := 20
/-- Input-independent part of the row-constant height (observed on one state: `12123`). -/
def rowConstC : Nat := 131072
/-- Height of every relief coefficient `a_j` (observed on one state: `576`). -/
def rowCoeffC : Nat := 8192

/-- **The open row-library bound** (Lean form of the design notes (C2) / `C'_H`): every row
of the stream has a constant of `Height (20·bitlen T + 2^17)` and relief coefficients of
`Height 2^13`. -/
def RowLibraryBound (T : Nat) (rows : List DiagRow) : Prop :=
  ∀ r, r∈rows → Height (rowConstSlope*bitLength T+rowConstC) r.constant ∧
    ∀ a, a∈r.coefficients → Height rowCoeffC a

/-- Python `stream_coefficient_bound(blueprint)['coefficient_height']` for the row stream `rows`
of the preliminary blueprint with `N` sources and padded target `T`. -/
def pyCoeffHeight (rows : List DiagRow) (N T : Nat) : Nat :=
  streamHeight rows (baseReliefs N T) (scale N T)

/-- The closed-form bound. -/
def closedHeight (N T : Nat) : Nat :=
  max (22*bitLength T+1413865) (16*bitLength T+12*bitLength (N+1)+320072)+1

theorem pyCoeffHeight_le_closed (rows : List DiagRow) (N T : Nat) (h : RowLibraryBound T rows) :
    pyCoeffHeight rows N T≤closedHeight N T := by
  unfold pyCoeffHeight closedHeight
  rw [baseReliefs_eq]
  apply streamHeight_le
  intro r hr
  obtain ⟨hc,ha⟩ := h r hr
  have := coefHt_expandRow_le r (upperRelief T) (scale N T) activeTemplate hc ha
    activeTemplate_height (upperRelief_height T) (scale_height N T)
  rw [activeTemplate_length] at this
  refine Nat.le_trans this ?_
  simp only [rowConstSlope,rowConstC,rowCoeffC] at this ⊢
  omega

/-- Every expanded coefficient of every row has `Height (closedHeight N T)` (numerator and
denominator at most `2^closedHeight`), under the row-library bound. -/
theorem expanded_height_closed (rows : List DiagRow) (N T : Nat) (h : RowLibraryBound T rows)
    (r : DiagRow) (hr : r∈rows) (q : Rat) (hq : q∈expandRow r (baseReliefs N T) (scale N T)) :
    Height (closedHeight N T) q := by
  rw [baseReliefs_eq] at hq
  obtain ⟨hc,ha⟩ := h r hr
  have := mem_expandRow_height r (upperRelief T) (scale N T) activeTemplate hc ha
    activeTemplate_height (upperRelief_height T) (scale_height N T) q hq
  rw [activeTemplate_length] at this
  refine height_mono this ?_
  simp only [closedHeight,rowConstSlope,rowConstC,rowCoeffC]
  omega

/-! ## 3. The interface names -/

/-- **`Ext.coeffHeight`**: the closed-form coefficient height
`H̄(x) = 528·|x| + 1413866`, input-determined, never computed from exterior states. -/
def coeffHeight (x : W) : Nat := 528*x.length+1413866

theorem coeffHeight_pos : ∀ x, 1≤coeffHeight x := by
  intro x; unfold coeffHeight; omega

theorem coeffHeight_bound : ∃ c d : Nat, ∀ x, coeffHeight x≤c*x.length+d :=
  ⟨528,1413866,fun _ => Nat.le_refl _⟩

/-- The explicit linear bound with numerals (`c = 528`, `d = 1413866`), for REG's clamp. -/
theorem coeffHeight_le_linear : ∀ x : W, coeffHeight x≤528*x.length+1413866 :=
  fun _ => Nat.le_refl _

/-- `coeffHeight` is exactly the linear function (it is defined so). -/
theorem coeffHeight_eq : ∀ x : W, coeffHeight x=528*x.length+1413866 := fun _ => rfl

/-! ## 4. Size of `N` and `T` on valid words -/

theorem bitLength_le_self (n : Nat) : bitLength n≤n := by
  unfold bitLength
  by_cases hn : n=0
  · simp [hn]
  · simp only [hn,↓reduceIte]
    have := (Nat.log2_lt hn).mpr (Nat.lt_two_pow_self (n:=n))
    omega

theorem bitLength_le_of_lt_pow {n k : Nat} (h : n<2^k) : bitLength n≤k := by
  unfold bitLength
  by_cases hn : n=0
  · simp [hn]
  · simp only [hn,↓reduceIte]
    have := (Nat.log2_lt hn).mpr h
    omega

theorem source_sizes {x : W} {src : BinarySource.Source} (h : BinarySource.parse x=some src) :
    srcN x≤12*x.length ∧ bitLength (srcT x)≤2*srcN x := by
  have hc : BinarySource.compile x=some (BinarySource.compileSource src) := by
    simp [BinarySource.compile,h]
  obtain ⟨_,hw,_,_,_,hT⟩ := BinarySource.compiled_contract x _ hc
  have hb := (BinarySource.compiled_triple_bound x _ hc).2
  rw [srcN_of_parse h,srcT_of_parse h]
  refine ⟨by omega,?_⟩
  apply bitLength_le_of_lt_pow
  rw [hw] at hT
  have e : (2:Nat)^(2*(3*(BinarySource.compileSource src).triples))=
      4^(3*(BinarySource.compileSource src).triples) := by
    rw [Nat.pow_mul]
  omega

theorem closedHeight_le_coeffHeight {x : W} {src : BinarySource.Source}
    (h : BinarySource.parse x=some src) : closedHeight (srcN x) (srcT x)≤coeffHeight x := by
  obtain ⟨hN,hT⟩ := source_sizes h
  have hb := bitLength_le_self (srcN x+1)
  unfold closedHeight coeffHeight
  omega

/-! ## 5. Domination: `H̄` bounds every row coefficient (consumed by schedule / Theorem B / FIB) -/

/-- **Domination.** If the row stream `rows x` of every valid word satisfies the row-library
bound, then `coeffHeight x` is at least the Python coefficient height of that stream. -/
theorem coeffHeight_dominates (rows : W → List DiagRow)
    (hrows : ∀ x src, BinarySource.parse x=some src → RowLibraryBound (srcT x) (rows x)) :
    ∀ x src, BinarySource.parse x=some src →
      pyCoeffHeight (rows x) (srcN x) (srcT x)≤coeffHeight x := by
  intro x src h
  exact Nat.le_trans (pyCoeffHeight_le_closed _ _ _ (hrows x src h)) (closedHeight_le_coeffHeight h)

/-- **Every expanded coefficient is bounded by `H̄`.** Under the row-library bound, every
coefficient `q` of `expand_row(row, base_reliefs, scale)` for every row of the stream of a valid
word has `|num q| ≤ 2^H̄` and `den q ≤ 2^H̄`, hence Python bit length `≤ H̄+1` and, by
`Height`, `|q| ≤ 2^H̄` and `q = 0 ∨ |q| ≥ 2^-H̄`. -/
theorem expanded_coefficient_height (rows : W → List DiagRow)
    (hrows : ∀ x src, BinarySource.parse x=some src → RowLibraryBound (srcT x) (rows x)) :
    ∀ x src, BinarySource.parse x=some src → ∀ r, r∈rows x →
      ∀ q, q∈expandRow r (baseReliefs (srcN x) (srcT x)) (scale (srcN x) (srcT x)) →
        Height (coeffHeight x) q := by
  intro x src h r hr q hq
  exact height_mono (expanded_height_closed _ _ _ (hrows x src h) r hr q hq)
    (closedHeight_le_coeffHeight h)

theorem ratBits_le_coefHt (p : List Rat) (q : Rat) (hq : q∈p) : Con.ratBits q≤coefHt p := by
  unfold coefHt
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  induction p with
  | nil => simp at hq
  | cons a t ih =>
    simp only [List.map_cons] at ih ⊢
    rw [maxList_cons]
    rcases List.mem_cons.mp hq with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- **Python bit lengths are bounded by `H̄`** (the exact Python reading of "H bounds the bit
lengths of numerators and denominators of all coefficients of all rows", ALL_MASK_BIJECTION
Lemma 6.8): under the row-library bound, `max(bitlen|num q|, bitlen den q) ≤ coeffHeight x`. -/
theorem expanded_coefficient_bits (rows : W → List DiagRow)
    (hrows : ∀ x src, BinarySource.parse x=some src → RowLibraryBound (srcT x) (rows x)) :
    ∀ x src, BinarySource.parse x=some src → ∀ r, r∈rows x →
      ∀ q, q∈expandRow r (baseReliefs (srcN x) (srcT x)) (scale (srcN x) (srcT x)) →
        Con.ratBits q≤coeffHeight x := by
  intro x src h r hr q hq
  exact Nat.le_trans (ratBits_le_coefHt _ q hq) (Nat.le_trans
    (coefHt_le_streamHeight (rows x) _ _ r hr) (coeffHeight_dominates rows hrows x src h))

end ConvexUnfolding.SectionI.Ext
