module

public import ConvexUnfolding.Polyhedron.Source.SourceComparisonBounds

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Actual source comparison-pyramid containment and plane decompositions.
Only the exterior's fixed comparison support checks remain as geometric
premises in the transfer lemmas; source arithmetic is proved from inputs. -/

set_option maxRecDepth 2000

@[expose] public section
namespace ConvexUnfolding.SectionE.SourceComparisonPyramid
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open SourceTargets SourceTargetBounds SourceHeightCompiler SourceRounding
  SourceReferenceGradients SourceReferenceCurvature SourcePlacement SourcePlacementInputs
  SourceConstructor SourceFinitePrecision SourcePrecisionBudget SourceSlopeOrder
  SourceChainSupport SourceReferencePlanes SourceFanReferenceSupport
  SourceRootedFan SourceFanGeometry SourceCurvatureCycle SourcePlaneJets
  PointwiseStellarAlgebra SourceComparisonBounds

/-- The unchanged fixed comparison pyramid has the three source roots
and apex `(1/2,centerY,2^-350)`. -/
def apex : Q3 := ⟨1/2,centerY,comparisonHeight⟩
def thirdRoot : Q3 := samplePoint (rootY,0)
def sideGradient : Gradient :=
  (-2*rootY*comparisonHeight/(rootY-centerY),comparisonHeight/(rootY-centerY))
def baseGradient : Gradient := (0,-comparisonHeight/centerY)

theorem rounded_heights_y (a : Sample) (bits : Nat) (rs : List Target) :
    (heightSamples a (roundedInputs a.1 bits rs)).map Prod.fst=
      rs.map (fun r => r.item.y) := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    change r.item.y::(heightSamples (heightStep a (roundedInput a.1 bits r))
      (roundedInputs r.item.y bits rs)).map Prod.fst=_
    exact congrArg (fun xs => r.item.y::xs) (ih (heightStep a (roundedInput a.1 bits r)))

theorem actual_heights_y (T L bits : Nat) (weights : List Nat) :
    (sourceHeights T L weights bits).map Prod.fst=
      (weightedSources T L weights).map Weighted.y := by
  rw [sourceHeights,sourceReliefs,rounded_heights_y]
  have h := congrArg (List.map Weighted.y) (targets_items nu T (weightedSources T L weights))
  simpa only [sourceTargets,List.map_map,Function.comp_def] using h

theorem indexedSources_y_upper (N T L i : Nat) (weights : List Nat)
    (hN : 0<N) (hT : 0<T) (hi : i+weights.length≤N) :
    ∀ r, r∈indexedSources N T L i weights → r.y≤centerY := by
  induction weights generalizing i with
  | nil => intro r hr; cases hr
  | cons w ws ih =>
    intro r hr
    change r∈(⟨literalSourceY N T L i,w⟩:Weighted)::indexedSources N T L (i+1) ws at hr
    rcases List.mem_cons.mp hr with he|ht
    · subst r
      rw [literalSourceY_eq]
      exact (sourceY_bounds N T L i hN hT (by simp only [List.length_cons] at hi; omega)).2
    · exact ih (i+1) (by simp only [List.length_cons] at hi; omega) r ht

theorem actual_height_coordinates (T L bits : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hs : weights.sum=3*T)
    (p : Sample) (hp : p∈sourceHeights T L weights bits) :
    lowerY≤p.1 ∧ p.1≤centerY ∧ 0≤p.2 ∧ p.2≤5*reliefSlope*p.1 := by
  have hmem : p.1∈(weightedSources T L weights).map Weighted.y := by
    rw [←actual_heights_y T L bits weights]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hmem
  have hl := indexedSources_y_lower weights.length T L 0 weights hN hT (by omega) r hr
  have hu := indexedSources_y_upper weights.length T L 0 weights hN hT (by omega) r hr
  have hb := actual_height_bound T L bits weights hN hT hs p hp
  have hm := fixed_bounds
  have hy : 0<p.1 := by grind
  have hratio : (centerY-p.1)/lowerY≤4 :=
    Rat.le_of_lt ((Rat.div_lt_iff hm.1).mpr (by grind))
  have hmul := Rat.mul_le_mul_of_nonneg_left hratio (Rat.le_of_lt hm.2.1)
  have hmul2 := Rat.mul_le_mul_of_nonneg_left hmul (Rat.le_of_lt hy)
  exact ⟨by grind,by grind,hb.1,by have h := hb.2; grind⟩

theorem positive_reliefs_heights (a : Sample) (bs : List Sample)
    (ho : YOrder a bs) (hr : PositiveReliefs a bs) (ha : 0≤a.2) :
    ∀ p, p∈bs → 0<p.2 := by
  induction bs generalizing a with
  | nil => intro p hp; cases hp
  | cons b bs ih =>
    have hay := yorder_positive a (b::bs) ho
    have hby := yorder_positive b bs ho.2
    have hratio : 0≤b.1/a.1 := by
      have h := Rat.mul_pos hby (CircuitBounds.inverse_positive a.1 hay)
      grind
    have hprod := Rat.mul_nonneg hratio ha
    have hrel := hr.1
    unfold birthRelief at hrel
    have hb : 0<b.2 := by grind
    intro p hp
    rcases List.mem_cons.mp hp with he|ht
    · subst p; exact hb
    · exact ih b ho.2 hr.2 (Rat.le_of_lt hb) p ht

theorem actual_height_positive (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    ∀ p, p∈sourceHeights T L weights (initialBits T weights.length L) → 0<p.2 :=
  positive_reliefs_heights _ _ (actual_heights_order T L weights hN hT _)
    (actual_positive_reliefs T L weights hN hT hw hs) (Rat.le_refl)

/-- All actual source points lie strictly below the base comparison plane,
with a strictly positive height at the proved initial precision. -/
theorem actual_below_comparison (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) (p : Sample)
    (hp : p∈sourceHeights T L weights (initialBits T weights.length L)) :
    0<p.1 ∧ p.1≤centerY ∧ 0<p.2 ∧ p.2*centerY<p.1*comparisonHeight := by
  have h := actual_height_coordinates T L _ weights hN hT hs p hp
  have hy : 0<p.1 := by have hm := fixed_bounds.1; grind
  have hz := actual_height_positive T L weights hN hT hw hs p hp
  have hmul := Rat.mul_le_mul_of_nonneg_right h.2.2.2 (Rat.le_of_lt fixed_center_bounds.1)
  have hstrict := Rat.mul_lt_mul_of_pos_right fixed_bounds.2.2.2.2 hy
  exact ⟨hy,h.2.1,hz,by grind⟩

/-- Slopes are bounded by the terminal normalized height. The strict source
slope order makes this a backward induction with no accumulated loss. -/
theorem gradients_y_lower (a : Sample) (bs : List Sample) (K : Rat)
    (ho : YOrder a bs) (hs : SlopeOrder a bs)
    (hb : ∀ p, p∈a::bs → p.2≤K*p.1) :
    ∀ g, g∈referenceGradients a bs → -K≤g.2 := by
  induction bs generalizing a with
  | nil =>
    intro g hg
    have he : g=terminalGradient a := List.mem_singleton.mp hg
    subst g
    have hy := yorder_positive a [] ho
    have hh := hb a (by simp)
    change -K≤-a.2/a.1
    have hinv := CircuitBounds.inverse_positive a.1 hy
    have hprod := Rat.mul_nonneg (show 0≤K*a.1-a.2 by grind) (Rat.le_of_lt hinv)
    have hn : a.1≠0 := by grind
    have heq : (K*a.1-a.2)*(1/a.1)=K+(-a.2)/a.1 := by grind
    rw [heq] at hprod
    grind
  | cons b bs ih =>
    have ht := ih b ho.2 hs.2 (fun p hp => hb p (List.mem_cons_of_mem a hp))
    intro g hg
    rcases List.mem_cons.mp hg with he|hm
    · subst g
      have hf := ht (firstGradient b bs) (by rw [referenceGradients_decomposition]; simp)
      have hh := hs.1
      grind
    · exact ht g hm

theorem gradient_incident_sample (a : Sample) (bs : List Sample) (ho : YOrder a bs)
    (g : Gradient) (hg : g∈referenceGradients a bs) :
    ∃ p, p∈a::bs ∧ planeValue g p=0 := by
  induction bs generalizing a with
  | nil =>
    have he : g=terminalGradient a := List.mem_singleton.mp hg
    subst g
    exact ⟨a,by simp,terminalGradient_incidence a (by have h := yorder_positive a [] ho; grind)⟩
  | cons b bs ih =>
    rcases List.mem_cons.mp hg with he|ht
    · subst g
      exact ⟨b,by simp,(edgeGradient_incidence a b (by have h := ho.1; grind)).2⟩
    · obtain ⟨p,hp,hi⟩ := ih b ho.2 ht
      exact ⟨p,List.mem_cons_of_mem a hp,hi⟩

theorem nonempty_gradient_incident_sample (a : Sample) (bs : List Sample)
    (hn : bs≠[]) (ho : YOrder a bs) (g : Gradient) (hg : g∈referenceGradients a bs) :
    ∃ p, p∈bs ∧ planeValue g p=0 := by
  cases bs with
  | nil => exact False.elim (hn rfl)
  | cons b bs =>
    rcases List.mem_cons.mp hg with he|ht
    · subst g
      exact ⟨b,by simp,(edgeGradient_incidence a b (by have h := ho.1; grind)).2⟩
    · exact gradient_incident_sample b bs ho.2 g ht

/-- Uniform upper comparison-apex plane height for every actual source
reference plane, including the terminal plane. -/
theorem actual_gradient_height_bound (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) (g : Gradient)
    (hg : g∈referenceGradients (rootY,0)
      (sourceHeights T L weights (initialBits T weights.length L))) :
    -(g.1/2+g.2*centerY)≤5*reliefSlope*centerY := by
  let bs := sourceHeights T L weights (initialBits T weights.length L)
  have ho := actual_heights_order T L weights hN hT (initialBits T weights.length L)
  have hso := actual_slope_order T L weights hN hT hw hs
  have hbound : ∀ p, p∈(rootY,0)::bs → p.2≤(5*reliefSlope)*p.1 := by
    intro p hp
    rcases List.mem_cons.mp hp with he|ht
    · subst p
      have h := Rat.mul_nonneg (show 0≤5*reliefSlope by have h := fixed_bounds.2.1; grind)
        (Rat.le_of_lt rootY_positive)
      exact h
    · exact (actual_height_coordinates T L _ weights hN hT hs p ht).2.2.2
  have hl := gradients_y_lower (rootY,0) bs (5*reliefSlope) ho hso hbound g hg
  have hn : bs≠[] := by
    intro he
    have hh := sourceHeights_length T L weights (initialBits T weights.length L)
    change bs.length=weights.length at hh
    rw [he] at hh
    simp only [List.length_nil] at hh
    omega
  obtain ⟨p,hp,hi⟩ := nonempty_gradient_incident_sample (rootY,0) bs hn ho g hg
  have hb := actual_height_coordinates T L _ weights hN hT hs p hp
  have hmul := Rat.mul_nonneg (show 0≤g.2+5*reliefSlope by grind)
    (show 0≤centerY-p.1 by grind)
  unfold planeValue at hi
  have hc := fixed_bounds.2.2.2.2
  grind

theorem actual_gradient_comparison_height (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) (g : Gradient)
    (hg : g∈referenceGradients (rootY,0)
      (sourceHeights T L weights (initialBits T weights.length L))) :
    -(g.1/2+g.2*centerY)<comparisonHeight := by
  have h := actual_gradient_height_bound T L weights hN hT hw hs g hg
  have hc := fixed_bounds.2.2.2.2
  grind

/-- Explicit coefficients of the source plane in the unchanged three-plane
comparison cone. -/
def sideWeight (g : Gradient) : Rat :=
  -g.1*(rootY-centerY)/(2*rootY*comparisonHeight)
def baseWeight (g : Gradient) : Rat :=
  -(g.1/2+g.2*rootY)*centerY/(rootY*comparisonHeight)
def parentWeight (g : Gradient) : Rat := 1-sideWeight g-baseWeight g

theorem weights_sum (g : Gradient) :
    parentWeight g+sideWeight g+baseWeight g=1 := by
  unfold parentWeight
  grind

theorem weights_identity (g : Gradient) (p : Q3) :
    leftValue g p=parentWeight g*p.z+
      sideWeight g*leftValue sideGradient p+baseWeight g*leftValue baseGradient p ∧
    rightValue g p=parentWeight g*p.z+
      sideWeight g*rightValue sideGradient p+baseWeight g*rightValue baseGradient p := by
  have hr : rootY≠0 := by have h := rootY_positive; grind
  have hc : centerY≠0 := by have h := fixed_center_bounds.1; grind
  have hd : rootY-centerY≠0 := by have h := fixed_center_bounds.2; grind
  have hh : comparisonHeight≠0 := by decide +kernel
  unfold leftValue rightValue sideGradient baseGradient parentWeight sideWeight baseWeight
  constructor <;> grind

theorem weights_nonnegative (g : Gradient) (hx : g.1≤0)
    (hr : g.1/2+g.2*rootY≤0)
    (hh : -(g.1/2+g.2*centerY)<comparisonHeight) :
    0<parentWeight g ∧ 0≤sideWeight g ∧ 0≤baseWeight g := by
  have hroot := rootY_positive
  have hcenter := fixed_center_bounds.1
  have hgap : 0<rootY-centerY := by have h := fixed_center_bounds.2; grind
  have hheight : 0<comparisonHeight := by decide +kernel
  have hsden : 0<2*rootY*comparisonHeight :=
    Rat.mul_pos (Rat.mul_pos (by decide) hroot) hheight
  have hbden := Rat.mul_pos hroot hheight
  have hside : 0≤sideWeight g := by
    have hp := Rat.mul_nonneg (show 0≤-g.1 by grind) (Rat.le_of_lt hgap)
    have hi := Rat.mul_nonneg hp (Rat.le_of_lt (CircuitBounds.inverse_positive _ hsden))
    unfold sideWeight
    grind
  have hbase : 0≤baseWeight g := by
    have hp := Rat.mul_nonneg (show 0≤-(g.1/2+g.2*rootY) by grind) (Rat.le_of_lt hcenter)
    have hi := Rat.mul_nonneg hp (Rat.le_of_lt (CircuitBounds.inverse_positive _ hbden))
    unfold baseWeight
    grind
  have he : sideWeight g+baseWeight g=-(g.1/2+g.2*centerY)/comparisonHeight := by
    unfold sideWeight baseWeight
    grind
  have hlt : sideWeight g+baseWeight g<1 := by
    rw [he]
    exact (Rat.div_lt_iff hheight).mpr (by grind)
  exact ⟨by unfold parentWeight; grind,hside,hbase⟩

/-- Every actual source plane has the required comparison-cone weights,
including a strictly positive weight on the zero parent plane. -/
theorem actual_comparison_weights (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) (q : Piece)
    (hq : q∈pieces (rootY,0) (sourceHeights T L weights (initialBits T weights.length L))) :
    0<parentWeight q.gradient ∧ 0≤sideWeight q.gradient ∧ 0≤baseWeight q.gradient := by
  have ho := actual_heights_order T L weights hN hT (initialBits T weights.length L)
  have hpos := actual_positive_reliefs T L weights hN hT hw hs
  have hsign := piece_sign _ _ ho hpos q hq
  have hx : q.gradient.1≤0 := by
    rcases hsign with ⟨_,_,_,h⟩|⟨_,_,h⟩ <;> grind
  have hsupport := actual_chain_support T L weights hN hT hw hs q hq (rootY,0) (by simp)
  have hh := actual_gradient_comparison_height T L weights hN hT hw hs q.gradient
    (piece_gradient_mem _ _ q hq)
  apply weights_nonnegative q.gradient hx _ hh
  have h := hsupport.1
  unfold planeValue at h
  grind

/-- Quantitative parent-plane weight, useful when carrying fixed strict
support reserves into the final nonzero-parameter schedule. -/
theorem actual_parentWeight_half (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) (g : Gradient)
    (hg : g∈referenceGradients (rootY,0)
      (sourceHeights T L weights (initialBits T weights.length L))) :
    (1:Rat)/2<parentWeight g := by
  have hb := actual_gradient_height_bound T L weights hN hT hw hs g hg
  have hc : 10*reliefSlope*centerY<comparisonHeight := by decide +kernel
  have hroot : rootY≠0 := by have h := rootY_positive; grind
  have hH : 0<comparisonHeight := by decide +kernel
  have heq : parentWeight g=1-(-(g.1/2+g.2*centerY)/comparisonHeight) := by
    unfold parentWeight sideWeight baseWeight
    grind
  have hratio : -(g.1/2+g.2*centerY)/comparisonHeight<(1:Rat)/2 :=
    (Rat.div_lt_iff hH).mpr (by grind)
  rw [heq]
  grind

end ConvexUnfolding.SectionE.SourceComparisonPyramid
