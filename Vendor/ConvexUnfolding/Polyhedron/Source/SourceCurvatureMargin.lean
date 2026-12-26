module

public import ConvexUnfolding.Polyhedron.Source.SourceMomentBounds

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
The literal source compiler's stronger positive-curvature assertion:
every actual reference-height curvature is greater than nu/(2*T). -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceCurvatureMargin
open Lean.Grind
open SourceMassBounds SourceTargets SourceHeightCompiler SourceConstructor SourcePlacementInputs
  SourcePlacement SourceFinitePrecision SourcePrecisionBudget CircuitBounds DyadicBounds

def halfMass (T : Nat) : Rat := nu/(2*(T:Rat))

theorem halfMass_twice (T : Nat) : halfMass T+halfMass T=nu/(T:Rat) := by
  unfold halfMass
  simp only [Rat.div_def,Rat.inv_mul_rev]
  grind

theorem tolerance_lt_halfMass (N T L : Nat) (hN : 0<N) (hT : 0<T) :
    tolerance N T L<halfMass T := by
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
  have hnu : 0<nu*(1/(T:Rat)) := Rat.mul_pos nu_positive (inverse_positive (T:Rat) ht)
  have hc : (1:Rat)/1000000<1/2 := by decide +kernel
  have hs := Rat.mul_lt_mul_of_pos_left hc hnu
  have he : nu*(1/(1000000*(T:Rat)))=(nu*(1/(T:Rat)))*(1/1000000) := by
    simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev,Rat.mul_assoc]
  have heh : halfMass T=(nu*(1/(T:Rat)))*(1/2) := by
    simp only [halfMass,Rat.div_def,Rat.one_mul,Rat.inv_mul_rev,Rat.mul_assoc]
  rw [←he,←heh] at hs
  unfold tolerance
  grind

theorem compiledCurvatures_lower (unit : Rat) (T : Nat) (y : Rat) (bits : Nat)
    (tol lower : Rat) (rs : List Target) (hc : Consistent unit T rs)
    (ho : Ordered y rs) (he : Errors y bits tol rs) (ht : 0<tol)
    (hm : ∀r, r∈rs → lower+tol<mass unit T r.item) :
    ∀k, k∈compiledCurvatures y bits rs → lower<k := by
  induction rs generalizing y with
  | nil => intro k hk; cases hk
  | cons r rs ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · have h := (current_error unit T y bits tol r rs hc ho he ht).1
      have hm' := hm r (by simp)
      grind
    · exact ih r.item.y hc.2 ho.2 he.2 (fun t ht => hm t (List.mem_cons_of_mem _ ht)) k hk

/-- Exact inherited lower margin, with no numerical error or positivity
certificate premise: it follows from the actual initial precision. -/
theorem source_curvature_lower (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    ∀k, k∈heightCurvatures (rootY,0)
      (sourceHeights T L weights (initialBits T weights.length L)) → halfMass T<k := by
  change ∀k, k∈heightCurvatures (rootY,0)
    (heightSamples (rootY,0) (roundedInputs rootY (initialBits T weights.length L)
      (sourceTargets T L weights))) → halfMass T<k
  rw [heightCurvatures_compiled]
  apply compiledCurvatures_lower nu T rootY (initialBits T weights.length L)
    (tolerance weights.length T L) (halfMass T) (sourceTargets T L weights)
    (targets_consistent nu T (weightedSources T L weights))
    (targets_ordered nu T (weightedSources T L weights) rootY
      (weightedSources_ordered T L weights hN hT))
    (initial_errors T L weights hN hT hs) (tolerance_positive weights.length T L hN hT)
  intro r hr
  have hitem : r.item∈weightedSources T L weights := by
    rw [←targets_items nu T (weightedSources T L weights)]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
  have hm := mass_lower nu T r.item nu_positive hT
    (weightedSources_positive T L weights hw r.item hitem)
  have ht := tolerance_lt_halfMass weights.length T L hN hT
  have hh := halfMass_twice T
  grind

end ConvexUnfolding.SectionC.SourceCurvatureMargin
