module

public import ConvexUnfolding.Polyhedron.Source.SourceConstructorInitial
public import ConvexUnfolding.Development.RationalHeight

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Reduced-numerator and denominator bounds for the actual source arithmetic.
The bounds concern the literal indexed source coordinates, backward targets,
integer-square-root reliefs, affine heights and solved reference gradients.
They do not assert a full constructor running-time or output-mesh bound. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceCoefficientHeights
open Lean.Grind
open ConvexUnfolding.RationalHeight
open SourceTargets SourceTargetBounds SourceHeightCompiler SourceReferenceGradients
  SourceRounding SourceConstructor SourcePlacementInputs SourcePlacement SourceFanGeometry
  SourcePrecisionBudget SourceFinitePrecision CircuitBounds DyadicBounds
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)

theorem height_natCast (n B : Nat) (hn : n≤2^B) : Height B (n:Rat) := by
  unfold Height
  rw [Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
  exact ⟨hn,Nat.one_le_two_pow⟩

theorem height_nat_bitLength (n : Nat) : Height (bitLength n) (n:Rat) :=
  height_natCast n (bitLength n) (bitLength_upper n)

theorem height_power_two (B : Nat) : Height B ((2:Rat)^B) := by
  have h := height_natCast (2^B) B (Nat.le_refl _)
  simpa only [Rat.natCast_pow,Rat.natCast_ofNat] using h

theorem rootY_height : Height 121 rootY := by unfold Height rootY delta; decide +kernel
theorem centerY_height : Height 242 centerY := by unfold Height centerY delta; decide +kernel
theorem nu_height : Height 600 nu := by unfold Height nu; decide +kernel
theorem million_height : Height 20 (1000000:Rat) := by unfold Height; decide +kernel
theorem half_height : Height 1 ((1:Rat)/2) := by unfold Height; decide +kernel

theorem epsilon_height (T L : Nat) : Height (20+bitLength T+L) (epsilon T L) := by
  have h := height_inv (height_mul (height_mul million_height (height_nat_bitLength T))
    (height_power_two L))
  simpa only [epsilon,Rat.div_def,Rat.one_mul] using h

def coordinateExponent (N T L : Nat) : Nat := 263+bitLength T+2*bitLength N+L

theorem sourceY_height (N T L i : Nat) (hi : i<N) :
    Height (coordinateExponent N T L) (literalSourceY N T L i) := by
  have hi' := height_natCast i (bitLength N)
    (Nat.le_trans (Nat.le_of_lt hi) (bitLength_upper N))
  have hratio := height_div hi' (height_nat_bitLength N)
  have h := height_mul centerY_height
    (height_sub height_one (height_mul (epsilon_height T L) hratio))
  rw [literalSourceY_eq]
  unfold sourceY
  exact height_mono h (by unfold coordinateExponent; omega)

theorem indexedSources_heights (N T L i : Nat) (weights : List Nat)
    (hi : i+weights.length≤N) :
    ∀r, r∈indexedSources N T L i weights → Height (coordinateExponent N T L) r.y := by
  induction weights generalizing i with
  | nil => intro r hr; simp only [indexedSources,List.not_mem_nil] at hr
  | cons w ws ih =>
    intro r hr
    change r∈(⟨literalSourceY N T L i,w⟩:Weighted)::indexedSources N T L (i+1) ws at hr
    rcases List.mem_cons.mp hr with hr|hr
    · subst r
      exact sourceY_height N T L i (by simp only [List.length_cons] at hi; omega)
    · exact ih (i+1) (by simp only [List.length_cons] at hi; omega) r hr

theorem weightedSources_heights (T L : Nat) (weights : List Nat) :
    ∀r, r∈weightedSources T L weights →
      Height (coordinateExponent weights.length T L) r.y :=
  indexedSources_heights weights.length T L 0 weights (by omega)

theorem weight_le_sum (weights : List Nat) (w : Nat) (hw : w∈weights) : w≤weights.sum := by
  induction weights with
  | nil => cases hw
  | cons a rest ih =>
    rcases List.mem_cons.mp hw with rfl|hw
    · simp only [List.sum_cons]; omega
    · have h := ih hw
      simp only [List.sum_cons]
      omega

theorem weight_height (T : Nat) (weights : List Nat) (hs : weights.sum=3*T)
    (w : Nat) (hw : w∈weights) : Height (bitLength T+2) (w:Rat) := by
  have hsum := weight_le_sum weights w hw
  rw [hs] at hsum
  have ht := Nat.mul_le_mul_left 3 (bitLength_upper T)
  have hpow : 3*2^(bitLength T)≤2^(bitLength T+2) := by
    rw [Nat.pow_add]
    change 3*2^(bitLength T)≤2^(bitLength T)*4
    omega
  exact height_natCast w (bitLength T+2) (Nat.le_trans hsum (Nat.le_trans ht hpow))

def massExponent (T : Nat) : Nat := 602+2*bitLength T
def wantedExponent (N T L : Nat) : Nat := N*(massExponent T+2*coordinateExponent N T L+1)

theorem weighted_mass_height (T L : Nat) (weights : List Nat) (hs : weights.sum=3*T)
    (r : Weighted) (hr : r∈weightedSources T L weights) : Height (massExponent T) (mass nu T r) := by
  have hw : r.weight∈weights := by
    rw [←weightedSources_weights T L weights]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
  have h := height_mul nu_height
    (height_div (weight_height T weights hs r.weight hw) (height_nat_bitLength T))
  exact height_mono h (by unfold massExponent; omega)

/-- The backward solve has a linear height recurrence; it does not duplicate
the entire rational representation of its tail at each source. -/
theorem wanted_heights (B M : Nat) (nu : Rat) (T : Nat) (rs : List Target)
    (hc : Consistent nu T rs) (hy : ∀r, r∈rs → Height B r.item.y)
    (hm : ∀r, r∈rs → Height M (mass nu T r.item)) :
    ∀r, r∈rs → Height (rs.length*(M+2*B+1)) r.wanted := by
  induction rs with
  | nil => intro r hr; cases hr
  | cons r rs ih =>
    have htail := ih hc.2 (fun t ht => hy t (List.mem_cons_of_mem _ ht))
      (fun t ht => hm t (List.mem_cons_of_mem _ ht))
    have hhead : Height ((rs.length+1)*(M+2*B+1)) r.wanted := by
      cases rs with
      | nil =>
        have hrec := hc.1
        change r.wanted=mass nu T r.item+0 at hrec
        rw [hrec,Rat.add_zero]
        exact height_mono (hm r (by simp)) (by simp only [List.length_nil]; omega)
      | cons next rest =>
        have hn := htail next (by simp)
        have hratio := height_div (hy next (by simp)) (hy r (by simp))
        have h := height_add (hm r (by simp)) (height_mul hratio hn)
        have hrec := hc.1
        change r.wanted=mass nu T r.item+(next.item.y/r.item.y)*next.wanted at hrec
        rw [hrec]
        apply height_mono h
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact hhead
    · apply height_mono (htail t ht)
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

theorem source_wanted_heights (T L : Nat) (weights : List Nat) (hs : weights.sum=3*T) :
    ∀r, r∈sourceTargets T L weights → Height (wantedExponent weights.length T L) r.wanted := by
  have hy : ∀r, r∈sourceTargets T L weights → Height (coordinateExponent weights.length T L) r.item.y := by
    intro r hr
    apply weightedSources_heights T L weights r.item
    rw [←targets_items nu T (weightedSources T L weights)]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
  have hm : ∀r, r∈sourceTargets T L weights → Height (massExponent T) (mass nu T r.item) := by
    intro r hr
    apply weighted_mass_height T L weights hs r.item
    rw [←targets_items nu T (weightedSources T L weights)]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
  have h := wanted_heights (coordinateExponent weights.length T L) (massExponent T) nu T
    (sourceTargets T L weights) (targets_consistent nu T (weightedSources T L weights)) hy hm
  rw [sourceTargets_length] at h
  exact h

/-- The actual dyadic rounded root has height p, rather than twice p: its
integer numerator is at most the common denominator 2^p before reduction. -/
theorem floorSqrt_height (q : Rat) (bits : Nat) (hq : 0≤q) (hq1 : q≤1) :
    Height bits (floorSqrt q bits) := by
  have hb := floorSqrt_bounds q bits hq
  have hu : floorSqrt q bits≤1 := by
    by_cases h : floorSqrt q bits≤1
    · exact h
    · have hgt : 1<floorSqrt q bits := by grind
      have hp := Rat.mul_pos (show 0<floorSqrt q bits-1 by grind)
        (show 0<floorSqrt q bits+1 by grind)
      have hh := hb.2.1
      grind
  have hc : 0<(2^bits:Nat) := Nat.pow_pos (by decide)
  have hcq : 0<((2^bits:Nat):Rat) := Rat.natCast_pos.mpr hc
  have hcn : ((2^bits:Nat):Rat)≠0 := by grind
  have hp := Rat.mul_le_mul_of_nonneg_right hu (Rat.le_of_lt hcq)
  have he : floorSqrt q bits*((2^bits:Nat):Rat)=(floorRoot q.num.natAbs q.den (2^bits):Rat) := by
    unfold floorSqrt rounded
    grind
  rw [he,Rat.one_mul] at hp
  have hn := Rat.natCast_le_natCast.mp hp
  unfold floorSqrt rounded Height
  rw [←Rat.intCast_natCast,←Rat.mkRat_eq_div]
  apply mkRat_bound _ _ _ hc
  · simpa only [Int.natAbs_natCast] using hn
  · exact Nat.le_refl _

theorem roundedInputs_heights (y : Rat) (bits : Nat) (rs : List Target)
    (hv : ValidBounds y rs) : ∀r, r∈roundedInputs y bits rs → Height bits r.2 := by
  induction rs generalizing y with
  | nil => intro r hr; cases hr
  | cons r rs ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact floorSqrt_height (factor y r.item.y*r.wanted) bits
        (Rat.mul_nonneg (Rat.le_of_lt hv.1) hv.2.1) hv.2.2.1
    · exact ih r.item.y hv.2.2.2 t ht

theorem source_relief_heights (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hs : weights.sum=3*T) (bits : Nat) :
    ∀r, r∈sourceReliefs T L weights bits → Height bits r.2 :=
  roundedInputs_heights rootY bits (sourceTargets T L weights)
    (weightedSources_valid_bounds T L weights hN hT hs)

theorem roundedInputs_coordinate_heights (B : Nat) (y : Rat) (bits : Nat) (rs : List Target)
    (hc : ∀r, r∈rs → Height B r.item.y) :
    ∀r, r∈roundedInputs y bits rs → Height B r.1 := by
  induction rs generalizing y with
  | nil => intro r hr; cases hr
  | cons r rs ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact hc r (by simp)
    · exact ih r.item.y (fun a ha => hc a (List.mem_cons_of_mem _ ha)) t ht

/-- One literal affine-height step adds at most 2B+p+1 bits. Iteration
therefore grows linearly in the number of sources, including the intermediate
heights, rather than by an unrestricted expression-tree bound. -/
theorem heightSamples_heights (B p H : Nat) (a : Sample) (rs : List Input)
    (hy : Height B a.1) (hh : Height H a.2)
    (hc : ∀r, r∈rs → Height B r.1) (hr : ∀r, r∈rs → Height p r.2) :
    ∀b, b∈heightSamples a rs →
      Height B b.1 ∧ Height (H+rs.length*(2*B+p+1)) b.2 := by
  induction rs generalizing a H with
  | nil => intro b hb; cases hb
  | cons r rs ih =>
    have hc0 := hc r (by simp)
    have hr0 := hr r (by simp)
    have hh0 : Height (B+B+H+p+1) (heightStep a r).2 :=
      height_add (height_mul (height_div hc0 hy) hh) hr0
    have ht := ih (H:=B+B+H+p+1) (a:=heightStep a r) hc0 hh0
      (fun t ht => hc t (List.mem_cons_of_mem _ ht))
      (fun t ht => hr t (List.mem_cons_of_mem _ ht))
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · refine ⟨hc0,height_mono hh0 ?_⟩
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · have h := ht b hb
      refine ⟨h.1,height_mono h.2 ?_⟩
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

def referenceHeightExponent (N T L bits : Nat) : Nat := N*(2*coordinateExponent N T L+bits+1)
def gradientExponent (N T L bits : Nat) : Nat :=
  2*referenceHeightExponent N T L bits+4*coordinateExponent N T L+6

theorem source_height_coefficients (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hs : weights.sum=3*T) (bits : Nat) :
    ∀a, a∈sourceHeights T L weights bits →
      Height (coordinateExponent weights.length T L) a.1 ∧
      Height (referenceHeightExponent weights.length T L bits) a.2 := by
  have hy : Height (coordinateExponent weights.length T L) rootY :=
    height_mono rootY_height (by unfold coordinateExponent; omega)
  have hc : ∀r, r∈sourceReliefs T L weights bits → Height (coordinateExponent weights.length T L) r.1 := by
    apply roundedInputs_coordinate_heights _ rootY bits (sourceTargets T L weights)
    intro r hr
    apply weightedSources_heights T L weights r.item
    rw [←targets_items nu T (weightedSources T L weights)]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
  have h := heightSamples_heights (coordinateExponent weights.length T L) bits 0
    (rootY,0) (sourceReliefs T L weights bits) hy height_zero hc
    (source_relief_heights T L weights hN hT hs bits)
  rw [sourceReliefs_length] at h
  simpa only [Nat.zero_add,sourceHeights,referenceHeightExponent] using h

theorem edgeGradient_heights (B H : Nat) (a b : Sample)
    (hay : Height B a.1) (hah : Height H a.2)
    (hby : Height B b.1) (hbh : Height H b.2) :
    Height (2*H+4*B+6) (edgeGradient a b).1 ∧
      Height (2*H+4*B+6) (edgeGradient a b).2 := by
  have hd := height_sub (height_mul half_height hby) (height_mul hay half_height)
  have hx := height_div
    (height_sub (height_mul (height_neg hah) hby) (height_mul hay (height_neg hbh))) hd
  have hy := height_div
    (height_sub (height_mul half_height (height_neg hbh)) (height_mul (height_neg hah) half_height)) hd
  exact ⟨height_mono hx (by omega),height_mono hy (by omega)⟩

theorem terminalGradient_heights (B H : Nat) (a : Sample)
    (hay : Height B a.1) (hah : Height H a.2) :
    Height (2*H+4*B+6) (terminalGradient a).1 ∧
      Height (2*H+4*B+6) (terminalGradient a).2 := by
  exact ⟨height_mono height_zero (by omega),
    height_mono (height_div (height_neg hah) hay) (by omega)⟩

theorem referenceGradients_heights (B H : Nat) (a : Sample) (rs : List Sample)
    (hay : Height B a.1) (hah : Height H a.2)
    (hr : ∀b, b∈rs → Height B b.1 ∧ Height H b.2) :
    ∀g, g∈referenceGradients a rs → Height (2*H+4*B+6) g.1 ∧ Height (2*H+4*B+6) g.2 := by
  induction rs generalizing a with
  | nil =>
    intro g hg
    have he : g=terminalGradient a := List.mem_singleton.mp hg
    subst g
    exact terminalGradient_heights B H a hay hah
  | cons b rs ih =>
    have hb := hr b (by simp)
    intro g hg
    rcases List.mem_cons.mp hg with rfl|hg
    · exact edgeGradient_heights B H a b hay hah hb.1 hb.2
    · exact ih b hb.1 hb.2 (fun c hc => hr c (List.mem_cons_of_mem _ hc)) g hg

theorem source_gradient_coefficients (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hs : weights.sum=3*T) (bits : Nat) :
    ∀g, g∈referenceGradients (rootY,0) (sourceHeights T L weights bits) →
      Height (gradientExponent weights.length T L bits) g.1 ∧
      Height (gradientExponent weights.length T L bits) g.2 := by
  exact referenceGradients_heights (coordinateExponent weights.length T L)
    (referenceHeightExponent weights.length T L bits) (rootY,0)
    (sourceHeights T L weights bits)
    (height_mono rootY_height (by unfold coordinateExponent; omega))
    (height_mono height_zero (Nat.zero_le _))
    (source_height_coefficients T L weights hN hT hs bits)

/-- The extra scalar stored by each literal normal circuit is its squared
reference gradient. Its reduced rational size is controlled as well. -/
theorem gradient_square_height (G : Nat) (g : Gradient)
    (hx : Height G g.1) (hy : Height G g.2) :
    Height (4*G+1) (g.1*g.1+g.2*g.2) :=
  height_mono (height_add (height_mul hx hx) (height_mul hy hy)) (by omega)

/-- Every rational coefficient of the computed reference gradients has the
displayed polynomial exponent at the unchanged initial retry precision. -/
theorem source_initial_gradient_coefficients (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hs : weights.sum=3*T) :
    let bits := initialBits T weights.length L
    ∀g, g∈referenceGradients (rootY,0) (sourceHeights T L weights bits) →
      Height (gradientExponent weights.length T L bits) g.1 ∧
      Height (gradientExponent weights.length T L bits) g.2 ∧
      Height (4*gradientExponent weights.length T L bits+1) (g.1*g.1+g.2*g.2) := by
  dsimp only
  intro g hg
  have h := source_gradient_coefficients T L weights hN hT hs
    (initialBits T weights.length L) g hg
  exact ⟨h.1,h.2,gradient_square_height _ g h.1 h.2⟩

end ConvexUnfolding.SectionC.SourceCoefficientHeights
