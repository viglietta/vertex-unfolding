module

public import ConvexUnfolding.Polyhedron.Source.SourceRootedFan

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Strict ordering of the actual source reference plane slopes. Positive
curvature alone would permit the opposite orientation; the actual positive
rounded reliefs supply the required negative x-coefficient sign. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceSlopeOrder
open Lean.Grind
open SourceReferenceGradients SourceReferenceCurvature SourceHeightCompiler
  SourceRootedFan SourceTargets SourceConstructor SourceMomentBounds SourcePlacement
  SourcePlacementInputs SourceFinitePrecision SourcePrecisionBudget CircuitBounds DyadicBounds

def PositiveReliefs (a : Sample) : List Sample → Prop
  | [] => True
  | b::bs => 0<birthRelief a b ∧ PositiveReliefs b bs

def SlopeOrder (a : Sample) : List Sample → Prop
  | [] => True
  | b::bs => (firstGradient b bs).2<(edgeGradient a b).2 ∧ SlopeOrder b bs

theorem positive_relief_edge_x (a b : Sample) (ha : 0<a.1) (_hb : 0<b.1) (hab : b.1<a.1)
    (hr : 0<birthRelief a b) : (edgeGradient a b).1<0 := by
  have han : a.1≠0 := by grind
  have habn : a.1≠b.1 := by grind
  have hratio : b.1/a.1<1 := (Rat.div_lt_iff ha).mpr (by simpa only [Rat.one_mul] using hab)
  have hw : 0<1-b.1/a.1 := by grind
  have he := relief_gradient a b han habn
  by_cases hx : (edgeGradient a b).1<0
  · exact hx
  · have hp := Rat.mul_nonneg (show 0≤(edgeGradient a b).1 by grind) (Rat.le_of_lt hw)
    grind

theorem firstGradient_x_nonpositive (a : Sample) (bs : List Sample)
    (ho : YOrder a bs) (hr : PositiveReliefs a bs) : (firstGradient a bs).1≤0 := by
  cases bs with
  | nil => change (0:Rat)≤0; decide
  | cons b bs =>
    exact Rat.le_of_lt (positive_relief_edge_x a b
      (yorder_positive a (b::bs) ho) (yorder_positive b bs ho.2) ho.1 hr.1)

theorem curvatureAt_firstGradient (a b : Sample) (bs : List Sample) (ho : YOrder a (b::bs)) :
    curvatureAt a b bs=((edgeGradient a b).1*(edgeGradient a b).1-
      (firstGradient b bs).1*(firstGradient b bs).1)/(2*b.1) := by
  have hay := yorder_positive a (b::bs) ho
  have hby := yorder_positive b bs ho.2
  have ha : a.1≠0 := by grind
  have hb : b.1≠0 := by grind
  have hab : a.1≠b.1 := by have h := ho.1; grind
  cases bs with
  | nil =>
    change initialCurvature a b=((edgeGradient a b).1*(edgeGradient a b).1-0*0)/(2*b.1)
    rw [initialCurvature_gradient a b ha hb hab]
    grind
  | cons c cs =>
    have hcy := yorder_positive c cs ho.2.2
    have hc : c.1≠0 := by grind
    have hbc : b.1≠c.1 := by have h := ho.2.1; grind
    exact curvatureAt_gradient a b c cs ha hb hc hab hbc

theorem negative_square_order (x y : Rat) (hx : x<0) (_hy : y≤0) (hs : y*y<x*x) : x<y := by
  by_cases h : x<y
  · exact h
  · have hp := Rat.mul_nonneg (show 0≤x-y by grind) (show 0≤-x-y by grind)
    grind

theorem positive_curvature_slope (a b : Sample) (bs : List Sample)
    (ho : YOrder a (b::bs)) (hr : PositiveReliefs a (b::bs)) (hk : 0<curvatureAt a b bs) :
    (firstGradient b bs).2<(edgeGradient a b).2 := by
  have hay := yorder_positive a (b::bs) ho
  have hby := yorder_positive b bs ho.2
  have hx := positive_relief_edge_x a b hay hby ho.1 hr.1
  have hnx := firstGradient_x_nonpositive b bs ho.2 hr.2
  have hK := curvatureAt_firstGradient a b bs ho
  have hd : 0<2*b.1 := by grind
  have hp := Rat.mul_pos hk hd
  have he : curvatureAt a b bs*(2*b.1)=
      (edgeGradient a b).1*(edgeGradient a b).1-(firstGradient b bs).1*(firstGradient b bs).1 := by
    rw [hK]
    have hn : 2*b.1≠0 := by grind
    grind
  rw [he] at hp
  have hxx := negative_square_order (edgeGradient a b).1 (firstGradient b bs).1 hx hnx (by grind)
  have hab : a.1≠b.1 := by have h := ho.1; grind
  have hleft := (edgeGradient_incidence a b hab).2
  have hright := firstGradient_incidence b bs ho.2
  by_cases hs : (firstGradient b bs).2<(edgeGradient a b).2
  · exact hs
  · have hm := Rat.mul_nonneg
      (show 0≤(firstGradient b bs).2-(edgeGradient a b).2 by grind) (Rat.le_of_lt hby)
    grind

theorem positive_curvatures_slope_order (a : Sample) (bs : List Sample)
    (ho : YOrder a bs) (hr : PositiveReliefs a bs) (hk : PositiveCurvatures a bs) :
    SlopeOrder a bs := by
  induction bs generalizing a with
  | nil => trivial
  | cons b bs ih =>
    exact ⟨positive_curvature_slope a b bs ho hr hk.1,ih b ho.2 hr.2 hk.2⟩

theorem firstGradient_y_max (a : Sample) (bs : List Sample) (hs : SlopeOrder a bs) :
    ∀g, g∈referenceGradients a bs → g.2≤(firstGradient a bs).2 := by
  induction bs generalizing a with
  | nil =>
    intro g hg
    have he : g=terminalGradient a := List.mem_singleton.mp hg
    subst g
    exact Rat.le_refl
  | cons b bs ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl|hg
    · exact Rat.le_refl
    · have ht := ih b hs.2 g hg
      have hh := hs.1
      change g.2≤(edgeGradient a b).2
      grind

theorem heightSamples_positive_reliefs (a : Sample) (rs : List Input)
    (hr : ∀r, r∈rs → 0<r.2) : PositiveReliefs a (heightSamples a rs) := by
  induction rs generalizing a with
  | nil => trivial
  | cons r rs ih =>
    refine ⟨?_,ih (heightStep a r) (fun t ht => hr t (List.mem_cons_of_mem _ ht))⟩
    have he := birthRelief_updated a (heightStep a r) r.2 rfl
    rw [he]
    exact hr r (by simp)

theorem actual_positive_reliefs (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w) (hs : weights.sum=3*T) :
    PositiveReliefs (rootY,0) (sourceHeights T L weights (initialBits T weights.length L)) := by
  have hv := weightedSources_valid_bounds T L weights hN hT hs
  have ha := initial_accepts T L weights hN hT hs hw
  have hp := (accept_properties rootY (initialBits T weights.length L)
    (tolerance weights.length T L) (sourceTargets T L weights) hv ha).2
  exact heightSamples_positive_reliefs (rootY,0) (sourceReliefs T L weights _) hp

/-- Actual positive balanced source input fixes the orientation and strict
ordering of every adjacent solved source plane, including the terminal base. -/
theorem actual_slope_order (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w) (hs : weights.sum=3*T) :
    SlopeOrder (rootY,0) (sourceHeights T L weights (initialBits T weights.length L)) := by
  exact positive_curvatures_slope_order _ _ (actual_heights_order T L weights hN hT _)
    (actual_positive_reliefs T L weights hN hT hw hs)
    (heightSamples_positive_curvatures (rootY,0) (sourceReliefs T L weights _)
      (source_curvatures_positive T L weights hN hT hw hs))

end ConvexUnfolding.SectionC.SourceSlopeOrder
