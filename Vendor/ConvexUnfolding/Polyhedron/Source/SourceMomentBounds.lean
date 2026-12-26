module

public import ConvexUnfolding.Polyhedron.Source.SourceMassBounds

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
The actual source positions lie on x=1/2 near the literal center. Their
positive scalar curvatures have the claimed compressed first moment. The
moment is also identified with the actual compiled reference height list. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceMomentBounds
open Lean.Grind
open SourceMassBounds SourceTargets SourceTargetBounds SourceHeightCompiler
  SourceReferenceCurvature SourceReferenceGradients SourceConstructor
  SourcePlacementInputs SourcePlacement SourcePrecisionBudget SourceFinitePrecision
  CircuitBounds DyadicBounds

def moment (center y : Rat) (bits : Nat) : List Target → Rat
  | [] => 0
  | r::rs => current y bits r rs*(r.item.y-center).abs+
      moment center r.item.y bits rs

def heightMoment (center : Rat) (a : Sample) : List Sample → Rat
  | [] => 0
  | p::ps => curvatureAt a p ps*(p.1-center).abs+heightMoment center p ps

theorem heightMoment_compiled (center : Rat) (a : Sample) (bits : Nat) (rs : List Target) :
    heightMoment center a (heightSamples a (roundedInputs a.1 bits rs))=
      moment center a.1 bits rs := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    change curvatureAt a (heightStep a (roundedInput a.1 bits r))
        (heightSamples (heightStep a (roundedInput a.1 bits r))
          (roundedInputs r.item.y bits rs))*(r.item.y-center).abs+
      heightMoment center (heightStep a (roundedInput a.1 bits r))
        (heightSamples (heightStep a (roundedInput a.1 bits r))
          (roundedInputs r.item.y bits rs))=_
    rw [heightStep_curvature]
    have ht := ih (heightStep a (roundedInput a.1 bits r))
    change heightMoment center (heightStep a (roundedInput a.1 bits r))
      (heightSamples (heightStep a (roundedInput a.1 bits r))
        (roundedInputs r.item.y bits rs))=moment center r.item.y bits rs at ht
    rw [ht]
    rfl

theorem moment_nonnegative (center y : Rat) (bits : Nat) (rs : List Target)
    (hk : InputPositiveCurvatures y (roundedInputs y bits rs)) :
    0≤moment center y bits rs := by
  induction rs generalizing y with
  | nil => change (0:Rat)≤0; decide
  | cons r rs ih =>
    have hp : 0<current y bits r rs := hk.1
    have ht := ih r.item.y hk.2
    have hm := Rat.mul_nonneg (Rat.le_of_lt hp) (show 0≤(r.item.y-center).abs from Rat.abs_nonneg)
    change 0≤current y bits r rs*(r.item.y-center).abs+moment center r.item.y bits rs
    grind

theorem moment_le (center y D : Rat) (bits : Nat) (rs : List Target)
    (hk : InputPositiveCurvatures y (roundedInputs y bits rs))
    (hd : ∀r, r∈rs → (r.item.y-center).abs≤D) :
    moment center y bits rs≤D*total y bits rs := by
  induction rs generalizing y with
  | nil => change (0:Rat)≤D*0; rw [Rat.mul_zero]; decide
  | cons r rs ih =>
    have hp : 0<current y bits r rs := hk.1
    have ht := ih r.item.y hk.2 (fun t ht => hd t (List.mem_cons_of_mem _ ht))
    have hm := Rat.mul_le_mul_of_nonneg_left (hd r (by simp)) (Rat.le_of_lt hp)
    change current y bits r rs*(r.item.y-center).abs+moment center r.item.y bits rs≤
      D*(current y bits r rs+total r.item.y bits rs)
    grind

theorem centerY_lt_delta : centerY<delta := by decide +kernel

theorem source_distance_eq (N T L i : Nat) (hN : 0<N) (hT : 0<T) (hi : i<N) :
    (literalSourceY N T L i-centerY).abs=
      centerY*epsilon T L*((i:Rat)/(N:Rat)) := by
  rw [literalSourceY_eq]
  have hs := (sourceY_bounds N T L i hN hT hi).2
  rw [Rat.abs_of_nonpos (show sourceY N T L i-centerY≤0 by grind)]
  unfold sourceY
  grind

theorem source_distance_lt (N T L i : Nat) (hN : 0<N) (hT : 0<T) (hi : i<N) :
    (literalSourceY N T L i-centerY).abs<centerY*epsilon T L := by
  rw [source_distance_eq N T L i hN hT hi]
  have hp := Rat.mul_pos fixed_center_bounds.1 (epsilon_bounds T L hT).1
  have h := Rat.mul_lt_mul_of_pos_left (index_fraction N i hN hi).2 hp
  simpa only [Rat.mul_one] using h

theorem indexedSources_distance (N T L : Nat) (weights : List Nat)
    (hN : 0<N) (hT : 0<T) (i : Nat) (hi : i+weights.length≤N) :
    ∀r, r∈indexedSources N T L i weights → (r.y-centerY).abs≤centerY*epsilon T L := by
  induction weights generalizing i with
  | nil => intro r hr; simp only [indexedSources,List.not_mem_nil] at hr
  | cons w ws ih =>
    intro r hr
    change r∈(⟨literalSourceY N T L i,w⟩:Weighted)::indexedSources N T L (i+1) ws at hr
    rcases List.mem_cons.mp hr with hr|hr
    · subst r
      exact Rat.le_of_lt (source_distance_lt N T L i hN hT (by
        simp only [List.length_cons] at hi
        omega))
    · exact ih (i+1) (by simp only [List.length_cons] at hi; omega) r hr

theorem sourceTargets_distance (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) :
    ∀r, r∈sourceTargets T L weights →
      (r.item.y-centerY).abs≤centerY*epsilon T L := by
  intro r hr
  have hitem : r.item∈weightedSources T L weights := by
    rw [←targets_items nu T (weightedSources T L weights)]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
  exact indexedSources_distance weights.length T L weights hN hT 0 (by omega) r.item hitem

theorem source_curvatures_positive (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    InputPositiveCurvatures rootY
      (sourceReliefs T L weights (initialBits T weights.length L)) := by
  apply roundedInputs_positive nu T rootY (initialBits T weights.length L)
    (tolerance weights.length T L) (sourceTargets T L weights)
    (targets_consistent nu T (weightedSources T L weights))
    (targets_ordered nu T (weightedSources T L weights) rootY
      (weightedSources_ordered T L weights hN hT))
    (initial_errors T L weights hN hT hs)
  intro r hr
  have hitem : r.item∈weightedSources T L weights := by
    rw [←targets_items nu T (weightedSources T L weights)]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
  have hm := mass_lower nu T r.item nu_positive hT
    (weightedSources_positive T L weights hw r.item hitem)
  have ht := tolerance_lt_mass weights.length T L hN hT
  grind

def momentBudget (T L : Nat) : Rat := 4*nu*delta/(1000000*(T:Rat)*(2:Rat)^L)

theorem momentBudget_eq (T L : Nat) : momentBudget T L=4*nu*delta*epsilon T L := by
  simp only [momentBudget,epsilon,Rat.div_def,Rat.one_mul]

/-- Literal source data at the proved initial precision satisfy the required
compressed moment bound. All signs, ordering, and rounding bounds are derived
from positive balanced input weights and the unchanged source formulas. -/
theorem source_moment (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    0≤moment centerY rootY (initialBits T weights.length L) (sourceTargets T L weights) ∧
      moment centerY rootY (initialBits T weights.length L) (sourceTargets T L weights)<
        momentBudget T L := by
  have hk := source_curvatures_positive T L weights hN hT hw hs
  have hm := moment_le centerY rootY (centerY*epsilon T L) (initialBits T weights.length L)
    (sourceTargets T L weights) hk (sourceTargets_distance T L weights hN hT)
  have htotal := source_total_mass T L weights hN hT hs
  have he := (epsilon_bounds T L hT).1
  have hD := Rat.mul_pos fixed_center_bounds.1 he
  have hfirst := Rat.mul_lt_mul_of_pos_left htotal hD
  have hsmall := Rat.mul_lt_mul_of_pos_right centerY_lt_delta he
  have hfour : 0<4*nu := Rat.mul_pos (by decide) nu_positive
  have hsecond := Rat.mul_lt_mul_of_pos_left hsmall hfour
  refine ⟨moment_nonnegative centerY rootY (initialBits T weights.length L)
    (sourceTargets T L weights) hk,?_⟩
  rw [momentBudget_eq]
  grind

theorem center_line_distance (y : Rat) :
    ((1/2:Rat)-1/2).abs+(y-centerY).abs=(y-centerY).abs := by
  have hz : ((1/2:Rat)-1/2).abs=0 := by decide +kernel
  rw [hz,Rat.zero_add]

/-- The moment is evaluated on the literal height list, rather than on an
unrelated approximate source list. All projected x-coordinates are 1/2, so
this is its full projected L1 first moment about (1/2, centerY). -/
theorem source_height_moment (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    0≤heightMoment centerY (rootY,0)
      (sourceHeights T L weights (initialBits T weights.length L)) ∧
      heightMoment centerY (rootY,0)
        (sourceHeights T L weights (initialBits T weights.length L))<momentBudget T L := by
  change 0≤heightMoment centerY (rootY,0)
    (heightSamples (rootY,0) (roundedInputs rootY (initialBits T weights.length L)
      (sourceTargets T L weights))) ∧ _
  rw [heightMoment_compiled]
  change 0≤moment centerY rootY (initialBits T weights.length L) (sourceTargets T L weights) ∧
    heightMoment centerY (rootY,0)
      (heightSamples (rootY,0) (roundedInputs rootY (initialBits T weights.length L)
        (sourceTargets T L weights)))<momentBudget T L
  rw [heightMoment_compiled]
  exact source_moment T L weights hN hT hw hs

end ConvexUnfolding.SectionC.SourceMomentBounds
