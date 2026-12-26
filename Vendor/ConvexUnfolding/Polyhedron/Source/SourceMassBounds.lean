module

public import ConvexUnfolding.Polyhedron.Source.SourceConstructorInitial

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Exact scalar curvature and mass bounds for the actual rounded source compiler.
The curvature list is proved equal to the list computed from its literal
affine height samples. Association with a global mesh's corner traversal is
a separate combinatorial statement, not an assumption hidden here. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceMassBounds
open Lean.Grind
open SourceTargets SourceTargetBounds SourceHeightCompiler SourceReferenceCurvature
  SourceReferenceGradients SourceConstructor SourcePlacementInputs SourcePlacement
  SourcePrecisionBudget SourceFinitePrecision CircuitBounds DyadicBounds

def current (y : Rat) (bits : Nat) (r : Target) (rs : List Target) : Rat :=
  actualCurvature y (roundedInput y bits r) (roundedInputs r.item.y bits rs)

def compiledCurvatures (y : Rat) (bits : Nat) : List Target → List Rat
  | [] => []
  | r::rs => current y bits r rs::compiledCurvatures r.item.y bits rs

def heightCurvatures (a : Sample) : List Sample → List Rat
  | [] => []
  | p::ps => curvatureAt a p ps::heightCurvatures p ps

def total (y : Rat) (bits : Nat) : List Target → Rat
  | [] => 0
  | r::rs => current y bits r rs+total r.item.y bits rs

def massError (nu : Rat) (T : Nat) (y : Rat) (bits : Nat) : List Target → Rat
  | [] => 0
  | r::rs => (current y bits r rs-mass nu T r.item).abs+
      massError nu T r.item.y bits rs

theorem current_nil (y : Rat) (bits : Nat) (r : Target) :
    current y bits r []=actualInitial y bits r := rfl

theorem current_cons (y : Rat) (bits : Nat) (r next : Target) (rs : List Target) :
    current y bits r (next::rs)=actualInitial y bits r-
      (next.item.y/r.item.y)*actualInitial r.item.y bits next := rfl

/-- Every scalar entry is the exact curvature of the corresponding actual
compiled height sample, including the subtraction due to its next birth. -/
theorem heightCurvatures_compiled (a : Sample) (bits : Nat) (rs : List Target) :
    heightCurvatures a (heightSamples a (roundedInputs a.1 bits rs))=
      compiledCurvatures a.1 bits rs := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    change curvatureAt a (heightStep a (roundedInput a.1 bits r))
        (heightSamples (heightStep a (roundedInput a.1 bits r))
          (roundedInputs r.item.y bits rs))::
      heightCurvatures (heightStep a (roundedInput a.1 bits r))
        (heightSamples (heightStep a (roundedInput a.1 bits r))
          (roundedInputs r.item.y bits rs))=_
    rw [heightStep_curvature]
    have ht := ih (heightStep a (roundedInput a.1 bits r))
    change heightCurvatures (heightStep a (roundedInput a.1 bits r))
      (heightSamples (heightStep a (roundedInput a.1 bits r))
        (roundedInputs r.item.y bits rs))=compiledCurvatures r.item.y bits rs at ht
    rw [ht]
    rfl

theorem compiledCurvatures_length (y : Rat) (bits : Nat) (rs : List Target) :
    (compiledCurvatures y bits rs).length=rs.length := by
  induction rs generalizing y with
  | nil => rfl
  | cons r rs ih => simp only [compiledCurvatures,List.length_cons,ih]

theorem compiledCurvatures_sum (y : Rat) (bits : Nat) (rs : List Target) :
    (compiledCurvatures y bits rs).sum=total y bits rs := by
  induction rs generalizing y with
  | nil => rfl
  | cons r rs ih => simp only [compiledCurvatures,List.sum_cons,total,ih]

theorem abs_strict (x tol : Rat) (hlo : -tol<x) (hhi : x<tol) : x.abs<tol := by
  by_cases h : 0≤x
  · rw [Rat.abs_of_nonneg h]
    exact hhi
  · rw [Rat.abs_of_nonpos (show x≤0 by grind)]
    grind

theorem abs_bounded (x : Rat) : Bounded x x.abs := by
  by_cases h : 0≤x
  · rw [Rat.abs_of_nonneg h]
    constructor <;> grind
  · rw [Rat.abs_of_nonpos (show x≤0 by grind)]
    constructor <;> grind

/-- The current source deviation is controlled by the two actual, one-sided
floor-square-root errors. The geometric parent ratio is derived from order. -/
theorem current_error (nu : Rat) (T : Nat) (y : Rat) (bits : Nat) (tol : Rat)
    (r : Target) (rs : List Target) (hc : Consistent nu T (r::rs))
    (ho : Ordered y (r::rs)) (he : Errors y bits tol (r::rs)) (ht : 0<tol) :
    -tol<current y bits r rs-mass nu T r.item ∧
      current y bits r rs-mass nu T r.item<tol := by
  cases rs with
  | nil =>
    rw [current_nil]
    have hrec := hc.1
    change r.wanted=mass nu T r.item+0 at hrec
    have hlo := he.1.1
    have hhi := he.1.2
    grind
  | cons next rest =>
    rw [current_cons]
    have hy := ordered_positive r.item.y (next::rest) ho.2
    have hny := ordered_positive next.item.y rest ho.2.2
    have hprod := Rat.mul_nonneg (Rat.le_of_lt hny)
      (Rat.le_of_lt (inverse_positive r.item.y hy))
    have hb : 0≤next.item.y/r.item.y := by grind
    have hblt : next.item.y/r.item.y<1 :=
      (Rat.div_lt_iff hy).mpr (by simpa only [Rat.one_mul] using ho.2.1)
    have hrec := hc.1
    change r.wanted=mass nu T r.item+(next.item.y/r.item.y)*next.wanted at hrec
    exact curvature_error r.wanted next.wanted (actualInitial y bits r)
      (actualInitial r.item.y bits next) (next.item.y/r.item.y) (mass nu T r.item)
      tol hrec hb (Rat.le_of_lt hblt) he.1.1 he.1.2 he.2.1.1 he.2.1.2

theorem current_abs_error (nu : Rat) (T : Nat) (y : Rat) (bits : Nat) (tol : Rat)
    (r : Target) (rs : List Target) (hc : Consistent nu T (r::rs))
    (ho : Ordered y (r::rs)) (he : Errors y bits tol (r::rs)) (ht : 0<tol) :
    (current y bits r rs-mass nu T r.item).abs<tol := by
  have h := current_error nu T y bits tol r rs hc ho he ht
  exact abs_strict _ _ h.1 h.2

theorem massError_le (nu : Rat) (T : Nat) (y : Rat) (bits : Nat) (tol : Rat)
    (rs : List Target) (hc : Consistent nu T rs) (ho : Ordered y rs)
    (he : Errors y bits tol rs) (ht : 0<tol) :
    massError nu T y bits rs≤(rs.length:Rat)*tol := by
  induction rs generalizing y with
  | nil =>
    change (0:Rat)≤0*tol
    rw [Rat.zero_mul]
    decide
  | cons r rs ih =>
    have hhead := current_abs_error nu T y bits tol r rs hc ho he ht
    have htail := ih r.item.y hc.2 ho.2 he.2
    change (current y bits r rs-mass nu T r.item).abs+massError nu T r.item.y bits rs≤
      ((rs.length+1:Nat):Rat)*tol
    rw [Rat.natCast_add]
    change _≤((rs.length:Rat)+1)*tol
    grind

theorem massError_lt (nu : Rat) (T : Nat) (y : Rat) (bits : Nat) (tol : Rat)
    (rs : List Target) (hn : 0<rs.length) (hc : Consistent nu T rs) (ho : Ordered y rs)
    (he : Errors y bits tol rs) (ht : 0<tol) :
    massError nu T y bits rs<(rs.length:Rat)*tol := by
  cases rs with
  | nil => simp only [List.length_nil] at hn; omega
  | cons r rs =>
    have hhead := current_abs_error nu T y bits tol r rs hc ho he ht
    have htail := massError_le nu T r.item.y bits tol rs hc.2 ho.2 he.2 ht
    change (current y bits r rs-mass nu T r.item).abs+massError nu T r.item.y bits rs<
      ((rs.length+1:Nat):Rat)*tol
    rw [Rat.natCast_add]
    change _<((rs.length:Rat)+1)*tol
    grind

theorem total_mass_gap (nu : Rat) (T : Nat) (y : Rat) (bits : Nat) (rs : List Target) :
    Bounded (total y bits rs-sumMass nu T rs) (massError nu T y bits rs) := by
  induction rs generalizing y with
  | nil =>
    change Bounded (0-0) 0
    constructor <;> grind
  | cons r rs ih =>
    have h := bounded_add (current y bits r rs-mass nu T r.item)
      (total r.item.y bits rs-sumMass nu T rs)
      (current y bits r rs-mass nu T r.item).abs (massError nu T r.item.y bits rs)
      (abs_bounded _) (ih r.item.y)
    change Bounded (current y bits r rs+total r.item.y bits rs-
      (mass nu T r.item+sumMass nu T rs))
      ((current y bits r rs-mass nu T r.item).abs+massError nu T r.item.y bits rs)
    have hid : current y bits r rs+total r.item.y bits rs-(mass nu T r.item+sumMass nu T rs)=
      (current y bits r rs-mass nu T r.item)+(total r.item.y bits rs-sumMass nu T rs) := by grind
    rw [hid]
    exact h

def massBudget (T L : Nat) : Rat := nu/(1000000*(T:Rat)*(2:Rat)^L)

theorem count_tolerance (N T L : Nat) (hN : 0<N) :
    (N:Rat)*tolerance N T L=massBudget T L := by
  have hn : (N:Rat)≠0 := by have h := Rat.natCast_pos.mpr hN; grind
  have hden : 1000000*(T:Rat)*(N:Rat)*(2:Rat)^L=
      (1000000*(T:Rat)*(2:Rat)^L)*(N:Rat) := by grind
  unfold tolerance massBudget
  rw [hden]
  have hid : (N:Rat)*(nu/((1000000*(T:Rat)*(2:Rat)^L)*(N:Rat)))=
      nu*((N:Rat)*(N:Rat)⁻¹)*(1000000*(T:Rat)*(2:Rat)^L)⁻¹ := by
    simp only [Rat.div_def,Rat.inv_mul_rev]
    grind
  rw [hid,Rat.mul_inv_cancel _ hn]
  simp only [Rat.mul_one,Rat.div_def]

theorem massBudget_eq (T L : Nat) : massBudget T L=nu*epsilon T L := by
  simp only [massBudget,epsilon,Rat.div_def,Rat.one_mul]

theorem massBudget_bounds (T L : Nat) (hT : 0<T) :
    0<massBudget T L ∧ massBudget T L<nu := by
  have he := epsilon_bounds T L hT
  rw [massBudget_eq]
  constructor
  · exact Rat.mul_pos nu_positive he.1
  · have h := Rat.mul_lt_mul_of_pos_left he.2 nu_positive
    simpa only [Rat.mul_one] using h

theorem source_sumMass (T L : Nat) (weights : List Nat) (hT : 0<T)
    (hs : weights.sum=3*T) : sumMass nu T (sourceTargets T L weights)=3*nu := by
  change sumMass nu T (targets nu T (weightedSources T L weights))=_
  rw [sumMass_targets,weightedSources_totalWeight,hs]
  have ht : (T:Rat)≠0 := by have h := Rat.natCast_pos.mpr hT; grind
  simp only [Rat.natCast_mul,Rat.natCast_ofNat]
  have hr : (3*(T:Rat))/(T:Rat)=3 := by
    simp only [Rat.div_def]
    rw [Rat.mul_assoc,Rat.mul_inv_cancel _ ht]
    simp only [Rat.mul_one]
  rw [hr]
  grind

/-- Uniform error for the actual literal initial precision. The exact factor
N cancels from the original tolerance; no retry or numerical premise remains. -/
theorem source_mass_error (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hs : weights.sum=3*T) :
    massError nu T rootY (initialBits T weights.length L) (sourceTargets T L weights)<
      massBudget T L := by
  have hc := targets_consistent nu T (weightedSources T L weights)
  have ho := targets_ordered nu T (weightedSources T L weights) rootY
    (weightedSources_ordered T L weights hN hT)
  have he := initial_errors T L weights hN hT hs
  have hn : 0<(sourceTargets T L weights).length := by rw [sourceTargets_length]; exact hN
  have h := massError_lt nu T rootY (initialBits T weights.length L)
    (tolerance weights.length T L) (sourceTargets T L weights) hn hc ho he
    (tolerance_positive weights.length T L hN hT)
  rw [sourceTargets_length,count_tolerance weights.length T L hN] at h
  exact h

theorem source_total_mass (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hs : weights.sum=3*T) :
    total rootY (initialBits T weights.length L) (sourceTargets T L weights)<4*nu := by
  have herror := source_mass_error T L weights hN hT hs
  have hbudget := massBudget_bounds T L hT
  have hgap := (total_mass_gap nu T rootY (initialBits T weights.length L)
    (sourceTargets T L weights)).2
  rw [source_sumMass T L weights hT hs] at hgap
  grind

/-- The mass bound applies directly to the list extracted from the actual
reference heights returned by the source constructor. -/
theorem source_height_total_mass (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hs : weights.sum=3*T) :
    (heightCurvatures (rootY,0)
      (sourceHeights T L weights (initialBits T weights.length L))).sum<4*nu := by
  change (heightCurvatures (rootY,0)
    (heightSamples (rootY,0) (roundedInputs rootY (initialBits T weights.length L)
      (sourceTargets T L weights)))).sum<_
  rw [heightCurvatures_compiled,compiledCurvatures_sum]
  exact source_total_mass T L weights hN hT hs

end ConvexUnfolding.SectionC.SourceMassBounds
