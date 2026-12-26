module

public import ConvexUnfolding.Polyhedron.Source.SourceTargetBounds

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. Actual weighted source list from the unchanged indexed projection
formula. Ordering, positivity, source count and weight preservation are
conclusions of the construction, not certificate fields. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourcePlacementInputs
open Lean.Grind
open SourcePlacement SourceTargets CircuitBounds DyadicBounds

def indexedSources (N T L : Nat) : Nat → List Nat → List Weighted
  | _,[] => []
  | i,w::ws => ⟨literalSourceY N T L i,w⟩::indexedSources N T L (i+1) ws

def weightedSources (T L : Nat) (weights : List Nat) : List Weighted :=
  indexedSources weights.length T L 0 weights

theorem indexedSources_length (N T L i : Nat) (weights : List Nat) :
    (indexedSources N T L i weights).length=weights.length := by
  induction weights generalizing i with
  | nil => rfl
  | cons w ws ih => simp only [indexedSources,List.length_cons,ih]

theorem indexedSources_weights (N T L i : Nat) (weights : List Nat) :
    (indexedSources N T L i weights).map Weighted.weight=weights := by
  induction weights generalizing i with
  | nil => rfl
  | cons w ws ih => simp only [indexedSources,List.map_cons,ih]

/-- Exact correspondence with enumeration of the original input list;
neither weights nor their order are changed. -/
theorem indexedSources_zipIdx (N T L i : Nat) (weights : List Nat) :
    indexedSources N T L i weights=
      (weights.zipIdx i).map (fun z => (⟨literalSourceY N T L z.2,z.1⟩:Weighted)) := by
  induction weights generalizing i with
  | nil => rfl
  | cons w ws ih => simp only [indexedSources,List.zipIdx_cons,List.map_cons,ih]

theorem weightedSources_length (T L : Nat) (weights : List Nat) :
    (weightedSources T L weights).length=weights.length :=
  indexedSources_length weights.length T L 0 weights

theorem weightedSources_weights (T L : Nat) (weights : List Nat) :
    (weightedSources T L weights).map Weighted.weight=weights :=
  indexedSources_weights weights.length T L 0 weights

theorem indexedSources_totalWeight (N T L i : Nat) (weights : List Nat) :
    SourceTargetBounds.totalWeight (indexedSources N T L i weights)=weights.sum := by
  induction weights generalizing i with
  | nil => rfl
  | cons w ws ih =>
    simp only [indexedSources,SourceTargetBounds.totalWeight,List.sum_cons,ih]

theorem weightedSources_totalWeight (T L : Nat) (weights : List Nat) :
    SourceTargetBounds.totalWeight (weightedSources T L weights)=weights.sum :=
  indexedSources_totalWeight weights.length T L 0 weights

theorem weightedSources_positive (T L : Nat) (weights : List Nat)
    (hw : ∀w, w∈weights → 0<w) :
    ∀r, r∈weightedSources T L weights → 0<r.weight := by
  intro r hr
  apply hw r.weight
  rw [←weightedSources_weights T L weights]
  exact List.mem_map.mpr ⟨r,hr,rfl⟩

theorem rootY_positive : 0<rootY := by
  have h := fixed_center_bounds
  grind

theorem rootY_le_one : rootY≤1 := by decide +kernel

theorem previousY_succ (N T L i : Nat) :
    previousY N T L (i+1)=sourceY N T L i := by
  simp only [previousY,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,↓reduceIte,
    Nat.add_sub_cancel]

theorem previousY_positive (N T L i : Nat)
    (hN : 0<N) (hT : 0<T) (hi : i≤N) : 0<previousY N T L i := by
  unfold previousY
  split
  next h => exact rootY_positive
  next h => exact (sourceY_bounds N T L (i-1) hN hT (by omega)).1

theorem indexedSources_ordered (N T L : Nat) (weights : List Nat)
    (hN : 0<N) (hT : 0<T) (i : Nat) (hi : i+weights.length≤N) :
    WeightedOrder (previousY N T L i) (indexedSources N T L i weights) := by
  induction weights generalizing i with
  | nil => exact previousY_positive N T L i hN hT (by simpa using hi)
  | cons w ws ih =>
    change literalSourceY N T L i<previousY N T L i ∧
      WeightedOrder (literalSourceY N T L i) (indexedSources N T L (i+1) ws)
    constructor
    · rw [literalSourceY_eq]
      exact sourceY_below_previous N T L i hN hT (by simp only [List.length_cons] at hi; omega)
    · have ht := ih (i+1) (by simp only [List.length_cons] at hi; omega)
      rw [previousY_succ,←literalSourceY_eq] at ht
      exact ht

theorem weightedSources_ordered (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) :
    WeightedOrder rootY (weightedSources T L weights) := by
  have h := indexedSources_ordered weights.length T L weights hN hT 0 (by omega)
  simpa only [weightedSources,previousY,↓reduceIte] using h

/-- The literal curvature scale and source error tolerance. -/
def nu : Rat := 1/(2:Rat)^600
def tolerance (N T L : Nat) : Rat := nu/(1000000*(T:Rat)*(N:Rat)*(2:Rat)^L)

theorem nu_eq_sourceNu : nu=SourceTargetBounds.sourceNu := rfl

theorem nu_positive : 0<nu := radius_pos 600

theorem nu_small : 6*nu≤1 := by decide +kernel

theorem tolerance_literal (N T L : Nat) :
    tolerance N T L=nu/((1000000*T*N*2^L:Nat):Rat) := by
  simp only [tolerance,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]

theorem tolerance_positive (N T L : Nat) (hN : 0<N) (hT : 0<T) :
    0<tolerance N T L := by
  have ht : 0<(T:Rat) := Rat.natCast_pos.mpr hT
  have hn : 0<(N:Rat) := Rat.natCast_pos.mpr hN
  have hp := power_pos L
  have hden : 0<1000000*(T:Rat)*(N:Rat)*(2:Rat)^L :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide) ht) hn) hp
  have h := Rat.mul_pos nu_positive (inverse_positive _ hden)
  unfold tolerance
  simpa only [Rat.div_def,Rat.one_mul] using h

theorem tolerance_lt_mass (N T L : Nat) (hN : 0<N) (hT : 0<T) :
    tolerance N T L<nu/(T:Rat) := by
  have ht : 0<(T:Rat) := Rat.natCast_pos.mpr hT
  have hn : 1≤(N:Rat) := by
    have h := Rat.natCast_le_natCast.mpr (show 1≤N by omega)
    simpa only [Rat.natCast_ofNat] using h
  have hp : 1≤(2:Rat)^L := power_one_le L
  have hprod := Rat.mul_nonneg (show 0≤(N:Rat)-1 by grind)
    (show 0≤(2:Rat)^L-1 by grind)
  have hlarge : 1000000*(T:Rat)≤1000000*(T:Rat)*(N:Rat)*(2:Rat)^L := by
    have hs : 1≤(N:Rat)*(2:Rat)^L := by grind
    have hm := Rat.mul_nonneg (show 0≤1000000*(T:Rat) by grind)
      (show 0≤(N:Rat)*(2:Rat)^L-1 by grind)
    grind
  have hi := positive_inverse_bound _ _ (show 0<1000000*(T:Rat) by grind) hlarge
  have hm := Rat.mul_le_mul_of_nonneg_left hi.2 (Rat.le_of_lt nu_positive)
  have hscale : nu*(1/(1000000*(T:Rat)))<nu/(T:Rat) := by
    have htinv := inverse_positive (T:Rat) ht
    have hnu : 0<nu*(1/(T:Rat)) := Rat.mul_pos nu_positive htinv
    have hc : (1:Rat)/1000000<1 := by decide +kernel
    have hh := Rat.mul_lt_mul_of_pos_left hc hnu
    have he : nu*(1/(1000000*(T:Rat)))=(nu*(1/(T:Rat)))*(1/1000000) := by
      simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev,Rat.mul_assoc]
    rw [he]
    simpa only [Rat.mul_one,Rat.div_def,Rat.one_mul] using hh
  unfold tolerance
  grind

theorem weightedSources_valid_bounds (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hsum : weights.sum=3*T) :
    SourceTargetBounds.ValidBounds rootY (targets nu T (weightedSources T L weights)) := by
  rw [nu_eq_sourceNu]
  apply SourceTargetBounds.normalized_targets_valid T (weightedSources T L weights)
    hT (weightedSources_ordered T L weights hN hT)
  rw [weightedSources_totalWeight]
  exact hsum

end ConvexUnfolding.SectionC.SourcePlacementInputs
