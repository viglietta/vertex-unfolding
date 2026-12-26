module

public import ConvexUnfolding.Polyhedron.Source.SourceFanReferenceSupport

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Uniform comparison-pyramid bounds for the actual rounded source heights.
The proof uses the actual target and square-root routines; the source count
and compression exponent are unrestricted. -/

set_option maxRecDepth 2000

@[expose] public section
namespace ConvexUnfolding.SectionE.SourceComparisonBounds
open Lean.Grind
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionD
open SourceTargets SourceTargetBounds SourceHeightCompiler SourceRounding
  SourceReferenceGradients SourcePlacement SourcePlacementInputs
  SourceConstructor SourceFinitePrecision SourcePrecisionBudget SourceSlopeOrder
  SourceChainSupport SourceFanReferenceSupport CircuitBounds DyadicBounds

/-- Fixed auxiliary constants, with ample slack below the unchanged
comparison apex height `2^-350`. They do not alter any construction input. -/
def lowerY : Rat := radius 122
def reliefSlope : Rat := radius 238
def comparisonHeight : Rat := radius 350

theorem fixed_bounds :
    0<lowerY ∧ 0<reliefSlope ∧ centerY<4*lowerY ∧
    3*nu≤2*reliefSlope*reliefSlope*lowerY ∧
    5*reliefSlope*centerY<comparisonHeight := by decide +kernel

theorem nonnegative_square_bound (a b : Rat) (_ha : 0≤a) (hb : 0≤b)
    (hs : a*a≤b*b) : a≤b := by
  by_cases h : a≤b
  · exact h
  · have hp := Rat.mul_pos (show 0<a-b by grind) (show 0<a+b by grind)
    grind

/-- The rounded relief divided by its current altitude is bounded by a
fixed constant times the fractional decrease in altitude. -/
theorem rounded_relief_bound (previousY : Rat) (bits : Nat) (r : Target)
    (hy : lowerY≤r.item.y) (ho : r.item.y<previousY)
    (hw : 0≤r.wanted) (hu : r.wanted≤3*nu) :
    0≤(roundedInput previousY bits r).2 ∧
      (roundedInput previousY bits r).2≤
        reliefSlope*r.item.y*((previousY-r.item.y)/previousY) := by
  have hm := fixed_bounds
  have hc : 0<r.item.y := by grind
  have hp : 0<previousY := by grind
  have hpn : previousY≠0 := by grind
  have hf := factor_positive previousY r.item.y hc ho
  have hs := floorSqrt_bounds (factor previousY r.item.y*r.wanted) bits
    (Rat.mul_nonneg (Rat.le_of_lt hf) hw)
  have hfactor := factor_quotient previousY r.item.y hpn
  have hr : 0≤(roundedInput previousY bits r).2 := hs.1
  have hsq : (roundedInput previousY bits r).2*(roundedInput previousY bits r).2≤
      factor previousY r.item.y*r.wanted := hs.2.1
  have hlim : 3*nu≤2*reliefSlope*reliefSlope*r.item.y := by
    have hmul := Rat.mul_nonneg (show 0≤2*reliefSlope*reliefSlope by
      have h := Rat.mul_nonneg (Rat.le_of_lt hm.2.1) (Rat.le_of_lt hm.2.1); grind)
      (show 0≤r.item.y-lowerY by grind)
    have h := hm.2.2.2.1
    grind
  have hg : 0<(previousY-r.item.y)/previousY := by
    have h := Rat.mul_pos (show 0<previousY-r.item.y by grind) (inverse_positive previousY hp)
    grind
  have hright : 0≤reliefSlope*r.item.y*((previousY-r.item.y)/previousY) :=
    Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos hm.2.1 hc) hg)
  have hprod := Rat.mul_nonneg (Rat.le_of_lt hf)
    (show 0≤2*reliefSlope*reliefSlope*r.item.y-r.wanted by grind)
  have hidentity : factor previousY r.item.y*(2*reliefSlope*reliefSlope*r.item.y)=
      (reliefSlope*r.item.y*((previousY-r.item.y)/previousY))*
      (reliefSlope*r.item.y*((previousY-r.item.y)/previousY)) := by
    rw [hfactor]
    grind
  have hsq' : (roundedInput previousY bits r).2*(roundedInput previousY bits r).2≤
      (reliefSlope*r.item.y*((previousY-r.item.y)/previousY))*
      (reliefSlope*r.item.y*((previousY-r.item.y)/previousY)) := by
    rw [←hidentity]
    grind
  exact ⟨hr,nonnegative_square_bound _ _ hr hright hsq'⟩

/-- Height bound preserved by every subsequent literal affine height step. -/
def HeightBound (p : Sample) : Prop :=
  0≤p.2 ∧ p.2≤p.1*(reliefSlope+reliefSlope*((centerY-p.1)/lowerY))

theorem heightStep_bound (a : Sample) (bits : Nat) (r : Target)
    (ha : lowerY≤a.1) (hy : lowerY≤r.item.y) (ho : r.item.y<a.1)
    (hw : 0≤r.wanted) (hu : r.wanted≤3*nu) (hb : HeightBound a) :
    HeightBound (heightStep a (roundedInput a.1 bits r)) := by
  have hm := fixed_bounds
  have hay : 0<a.1 := by grind
  have hry : 0<r.item.y := by grind
  have han : a.1≠0 := by grind
  have hmn : lowerY≠0 := by grind
  have hr := rounded_relief_bound a.1 bits r hy ho hw hu
  have hfrac : 0<r.item.y/a.1 := by
    have h := Rat.mul_pos hry (inverse_positive a.1 hay)
    grind
  have hnonneg := Rat.mul_nonneg (Rat.le_of_lt hfrac) hb.1
  have hscale := Rat.mul_le_mul_of_nonneg_left hb.2 (Rat.le_of_lt hfrac)
  have heq : (r.item.y/a.1)*(a.1*(reliefSlope+reliefSlope*((centerY-a.1)/lowerY)))=
      r.item.y*(reliefSlope+reliefSlope*((centerY-a.1)/lowerY)) := by grind
  rw [heq] at hscale
  have hinv := (positive_inverse_bound a.1 lowerY hm.1 ha).2
  have hgap : 0≤reliefSlope*r.item.y*(a.1-r.item.y) := by
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hm.2.1) (Rat.le_of_lt hry))
      (by grind)
  have hterm := Rat.mul_le_mul_of_nonneg_left hinv hgap
  unfold HeightBound heightStep roundedInput
  change 0≤(r.item.y/a.1)*a.2+(roundedInput a.1 bits r).2 ∧ _
  constructor
  · grind
  · change (r.item.y/a.1)*a.2+(roundedInput a.1 bits r).2≤
        r.item.y*(reliefSlope+reliefSlope*((centerY-r.item.y)/lowerY))
    have heq1 : reliefSlope*r.item.y*((a.1-r.item.y)/a.1)=
      reliefSlope*r.item.y*(a.1-r.item.y)*(1/a.1) := by grind
    have heq2 : r.item.y*(reliefSlope+reliefSlope*((centerY-a.1)/lowerY))+
        reliefSlope*r.item.y*(a.1-r.item.y)*(1/lowerY)=
        r.item.y*(reliefSlope+reliefSlope*((centerY-r.item.y)/lowerY)) := by grind
    rw [heq1] at hr
    have hsum : (r.item.y/a.1)*a.2+(roundedInput a.1 bits r).2≤
        r.item.y*(reliefSlope+reliefSlope*((centerY-a.1)/lowerY))+
        reliefSlope*r.item.y*(a.1-r.item.y)*(1/lowerY) := by grind
    rwa [heq2] at hsum

/-- The first sample has precisely the fixed center y-coordinate. -/
theorem first_height_bound (bits : Nat) (r : Target)
    (hy : r.item.y=centerY) (hw : 0≤r.wanted) (hu : r.wanted≤3*nu) :
    HeightBound (heightStep (rootY,0) (roundedInput rootY bits r)) := by
  have hlow : lowerY≤centerY := by decide +kernel
  have hr := rounded_relief_bound rootY bits r (by rw [hy]; exact hlow)
    (by rw [hy]; exact fixed_center_bounds.2) hw hu
  have hp : 0<rootY := rootY_positive
  have hc := fixed_center_bounds.1
  have hratio : (rootY-centerY)/rootY≤1 :=
    Rat.le_of_lt ((Rat.div_lt_iff hp).mpr (by grind))
  have hmul := Rat.mul_le_mul_of_nonneg_left hratio
    (Rat.le_of_lt (Rat.mul_pos fixed_bounds.2.1 hc))
  have hb : (roundedInput rootY bits r).2≤centerY*reliefSlope := by
    calc
      (roundedInput rootY bits r).2 ≤
          reliefSlope*r.item.y*((rootY-r.item.y)/rootY) := hr.2
      _ = reliefSlope*centerY*((rootY-centerY)/rootY) := by rw [hy]
      _ ≤ reliefSlope*centerY := by simpa only [Rat.mul_one] using hmul
      _ = centerY*reliefSlope := Rat.mul_comm _ _
  have he : heightStep (rootY,0) (roundedInput rootY bits r)=
      (centerY,(roundedInput rootY bits r).2) := by
    apply Prod.ext
    · exact hy
    · change (r.item.y/rootY)*0+(roundedInput rootY bits r).2=(roundedInput rootY bits r).2
      simp only [Rat.mul_zero,Rat.zero_add]
  rw [he]
  change 0≤(roundedInput rootY bits r).2 ∧
    (roundedInput rootY bits r).2≤centerY*(reliefSlope+reliefSlope*((centerY-centerY)/lowerY))
  simp only [Rat.sub_self,Rat.div_def,Rat.zero_mul,Rat.mul_zero,Rat.add_zero]
  exact ⟨hr.1,hb⟩

/-- The affine-height induction telescopes the y gaps. Its bound has no
factor depending on the number of source vertices. -/
theorem heightSamples_bound (a : Sample) (bits : Nat) (rs : List Target)
    (ha : lowerY≤a.1) (ho : Ordered a.1 rs) (hb : HeightBound a)
    (hr : ∀ r, r∈rs → lowerY≤r.item.y ∧ 0≤r.wanted ∧ r.wanted≤3*nu) :
    ∀ p, p∈heightSamples a (roundedInputs a.1 bits rs) → HeightBound p := by
  induction rs generalizing a with
  | nil => intro p hp; cases hp
  | cons r rs ih =>
    have hh := hr r (by simp)
    have hstep := heightStep_bound a bits r ha hh.1 ho.1 hh.2.1 hh.2.2 hb
    intro p hp
    change p∈heightStep a (roundedInput a.1 bits r)::
      heightSamples (heightStep a (roundedInput a.1 bits r))
        (roundedInputs r.item.y bits rs) at hp
    rcases List.mem_cons.mp hp with he|ht
    · subst p; exact hstep
    · exact ih (heightStep a (roundedInput a.1 bits r)) hh.1 ho.2 hstep
        (fun t ht => hr t (List.mem_cons_of_mem _ ht)) p ht

theorem indexedSources_y_lower (N T L i : Nat) (weights : List Nat)
    (hN : 0<N) (hT : 0<T) (hi : i+weights.length≤N) :
    ∀ r, r∈indexedSources N T L i weights → lowerY≤r.y := by
  induction weights generalizing i with
  | nil => intro r hr; cases hr
  | cons w ws ih =>
    intro r hr
    change r∈(⟨literalSourceY N T L i,w⟩:Weighted)::indexedSources N T L (i+1) ws at hr
    rcases List.mem_cons.mp hr with he|ht
    · subst r
      rw [literalSourceY_eq]
      exact sourceY_lower N T L i hN hT (by simp only [List.length_cons] at hi; omega)
    · exact ih (i+1) (by simp only [List.length_cons] at hi; omega) r ht

theorem actual_target_bounds (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hs : weights.sum=3*T) :
    ∀ r, r∈sourceTargets T L weights →
      lowerY≤r.item.y ∧ 0≤r.wanted ∧ r.wanted≤3*nu := by
  intro r hr
  have hi : r.item∈weightedSources T L weights := by
    rw [←targets_items nu T (weightedSources T L weights)]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
  have hl := indexedSources_y_lower weights.length T L 0 weights hN hT (by omega) r.item hi
  have hb := target_wanted_bounds nu T rootY (weightedSources T L weights)
    (Rat.le_of_lt nu_positive) hT (weightedSources_ordered T L weights hN hT) r hr
  have hw := weightedSources_totalWeight T L weights
  rw [hs] at hw
  have ht : (T:Rat)≠0 := by have h := Rat.natCast_pos.mpr hT; grind
  rw [hw] at hb
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at hb
  have he : nu*(3*(T:Rat)/(T:Rat))=3*nu := by grind
  rw [he] at hb
  exact ⟨hl,hb.1,hb.2.2⟩

theorem sourceTargets_first (T L w : Nat) (ws : List Nat) :
    ∃ r rs, sourceTargets T L (w::ws)=r::rs ∧ r.item.y=centerY := by
  unfold sourceTargets weightedSources indexedSources targets
  refine ⟨_,_,rfl,?_⟩
  exact (literalSourceY_eq _ _ _ _).trans (sourceY_first _ _ _)

/-- Every actual source height obeys the uniform comparison bound at every
rounding precision. Strict positivity is supplied separately at the proved
initial precision. -/
theorem actual_height_bound (T L bits : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hs : weights.sum=3*T) :
    ∀ p, p∈sourceHeights T L weights bits → HeightBound p := by
  have hr := actual_target_bounds T L weights hN hT hs
  have ho := targets_ordered nu T (weightedSources T L weights) rootY
    (weightedSources_ordered T L weights hN hT)
  obtain ⟨w,ws,he⟩ : ∃ w ws, weights=w::ws := by
    cases weights with
    | nil => simp at hN
    | cons w ws => exact ⟨w,ws,rfl⟩
  subst weights
  obtain ⟨r,rs,ht,hy⟩ := sourceTargets_first T L w ws
  change Ordered rootY (sourceTargets T L (w::ws)) at ho
  rw [ht] at ho hr
  have hh := hr r (by simp)
  have hf := first_height_bound bits r hy hh.2.1 hh.2.2
  intro p hp
  change p∈heightSamples (rootY,0) (roundedInputs rootY bits (sourceTargets T L (w::ws))) at hp
  rw [ht] at hp
  change p∈heightStep (rootY,0) (roundedInput rootY bits r)::
    heightSamples (heightStep (rootY,0) (roundedInput rootY bits r)) (roundedInputs r.item.y bits rs) at hp
  rcases List.mem_cons.mp hp with he|ht
  · subst p; exact hf
  · exact heightSamples_bound _ bits rs hh.1 ho.2 hf
      (fun t ht => hr t (List.mem_cons_of_mem _ ht)) p ht

end ConvexUnfolding.SectionE.SourceComparisonBounds
