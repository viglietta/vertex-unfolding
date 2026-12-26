module

public import ConvexUnfolding.Polyhedron.Source.SourcePlacementInputs
public import ConvexUnfolding.Polyhedron.Source.SourceFinitePrecision

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. Direct binary-size bounds for the actual source projection and
its initial square-root precision. This module uses the literal valid input
positions; no successful search or numerical lower bound is an input. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourcePrecisionBudget
open Lean.Grind
open SourcePlacement SourcePlacementInputs SourceTargets SourceHeightCompiler
  SourceRounding SourceFinitePrecision CircuitBounds DyadicBounds
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)

theorem mul_lower (a b A B : Rat) (ha0 : 0≤a) (hb0 : 0≤b)
    (ha : a≤A) (hb : b≤B) : a*b≤A*B := by
  have hA : 0≤A := by grind
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ha hb0)
    (Rat.mul_le_mul_of_nonneg_left hb hA)

theorem radius_add (a b : Nat) : radius (a+b)=radius a*radius b := by
  unfold radius
  rw [power_add]
  simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev]
  exact Rat.mul_comm _ _

theorem reciprocal_nat_lower (n : Nat) (hn : 0<n) :
    radius (bitLength n)≤1/(n:Rat) := by
  have hp : (n:Rat)≤power (bitLength n) := by
    have h := Rat.natCast_le_natCast.mpr (bitLength_upper n)
    simpa only [Rat.natCast_pow,Rat.natCast_ofNat,power] using h
  exact (positive_inverse_bound _ _ (Rat.natCast_pos.mpr hn) hp).2

theorem fixed_projection_bounds :
    radius 121≤centerY ∧ radius 2≤rootY-centerY ∧
      radius 20≤(1:Rat)/1000000 ∧ radius 1=(1:Rat)/2 := by decide +kernel

theorem epsilon_lower (T L : Nat) (hT : 0<T) :
    radius (20+bitLength T+L)≤epsilon T L := by
  have ht := reciprocal_nat_lower T hT
  have hfirst := mul_lower (radius 20) (radius (bitLength T))
    ((1:Rat)/1000000) (1/(T:Rat)) (radius_nonneg _) (radius_nonneg _)
    fixed_projection_bounds.2.2.1 ht
  have hlast := Rat.mul_le_mul_of_nonneg_right hfirst (radius_nonneg L)
  rw [←radius_add,←radius_add] at hlast
  have he : ((1:Rat)/1000000*(1/(T:Rat)))*radius L=epsilon T L := by
    unfold epsilon radius power
    simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev]
    grind
  rwa [he] at hlast

theorem epsilon_le_half (T L : Nat) (hT : 0<T) : epsilon T L≤(1:Rat)/2 := by
  have ht : 1≤(T:Rat) := by
    have h := Rat.natCast_le_natCast.mpr (show 1≤T by omega)
    simpa only [Rat.natCast_ofNat] using h
  have hp := power_one_le L
  have hprod := Rat.mul_nonneg (show 0≤(T:Rat)-1 by grind)
    (show 0≤power L-1 by grind)
  have hden : 1000000≤1000000*(T:Rat)*(2:Rat)^L := by
    change 1000000≤1000000*(T:Rat)*power L
    grind
  have hi := positive_inverse_bound _ _ (show (0:Rat)<1000000 by decide) hden
  have hsmall : (1:Rat)/1000000≤1/2 := by decide +kernel
  exact Rat.le_trans hi.2 hsmall

theorem sourceY_lower (N T L i : Nat) (hN : 0<N) (hT : 0<T) (hi : i<N) :
    radius 122≤sourceY N T L i := by
  have he := epsilon_bounds T L hT
  have hf := index_fraction N i hN hi
  have hprod := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hf.2) (Rat.le_of_lt he.1)
  have hhalf := epsilon_le_half T L hT
  have hr : (1:Rat)/2≤1-epsilon T L*((i:Rat)/(N:Rat)) := by grind
  have hlo := mul_lower (radius 121) (radius 1) centerY
    (1-epsilon T L*((i:Rat)/(N:Rat))) (radius_nonneg _) (radius_nonneg _)
    fixed_projection_bounds.1 (by rw [fixed_projection_bounds.2.2.2]; exact hr)
  rw [←radius_add] at hlo
  exact hlo

theorem previousY_le_one (N T L i : Nat) (hN : 0<N) (hT : 0<T) (hi : i<N) :
    previousY N T L i≤1 := by
  unfold previousY
  split
  next h => exact rootY_le_one
  next h =>
    have hb := (sourceY_bounds N T L (i-1) hN hT (by omega)).2
    have hc := fixed_center_bounds.2
    have hr := rootY_le_one
    grind

theorem sourceY_step (N T L i : Nat) :
    sourceY N T L i-sourceY N T L (i+1)=centerY*epsilon T L*(1/(N:Rat)) := by
  unfold sourceY
  simp only [Rat.natCast_add,Rat.natCast_ofNat]
  grind

def gapExponent (N T L : Nat) : Nat := 141+bitLength T+bitLength N+L

theorem source_gap_lower (N T L i : Nat) (hN : 0<N) (hT : 0<T) (hi : i<N) :
    radius (gapExponent N T L)≤previousY N T L i-sourceY N T L i := by
  cases i with
  | zero =>
    have hm := radius_mono 2 (gapExponent N T L) (by unfold gapExponent; omega)
    have hc := fixed_projection_bounds.2.1
    simpa only [previousY,↓reduceIte,sourceY_first] using Rat.le_trans hm hc
  | succ i =>
    rw [previousY_succ,sourceY_step]
    have he := epsilon_lower T L hT
    have hn := reciprocal_nat_lower N hN
    have hfirst := mul_lower (radius 121) (radius (20+bitLength T+L))
      centerY (epsilon T L) (radius_nonneg _) (radius_nonneg _)
      fixed_projection_bounds.1 he
    have hlast := mul_lower (radius 121*radius (20+bitLength T+L)) (radius (bitLength N))
      (centerY*epsilon T L) (1/(N:Rat))
      (Rat.mul_nonneg (radius_nonneg _) (radius_nonneg _)) (radius_nonneg _) hfirst hn
    rw [←radius_add,←radius_add] at hlast
    rw [show gapExponent N T L=121+(20+bitLength T+L)+bitLength N by
      unfold gapExponent; omega]
    exact hlast

theorem factor_quotient (previous current : Rat) (hp : previous≠0) :
    factor previous current=current*(previous-current)*(previous-current)*(1/(2*previous*previous)) := by
  unfold factor
  have hpnz : 2*previous*previous≠0 := by grind
  grind

theorem factor_lower_from_gap (previous current lower gap : Rat)
    (hp : 0<previous) (hp1 : previous≤1) (hl : 0≤lower) (hg : 0≤gap)
    (hc : lower≤current) (hgap : gap≤previous-current) :
    lower*gap*gap*(1/2)≤factor previous current := by
  have hden : 0<2*previous*previous := Rat.mul_pos (Rat.mul_pos (by decide) hp) hp
  have hupper : 2*previous*previous≤2 := by
    have hh := Rat.mul_nonneg (Rat.le_of_lt hp) (show 0≤1-previous by grind)
    grind
  have hi := positive_inverse_bound 2 (2*previous*previous) hden hupper
  have hfirst := mul_lower lower gap current (previous-current) hl hg hc hgap
  have hsecond := mul_lower (lower*gap) gap (current*(previous-current)) (previous-current)
    (Rat.mul_nonneg hl hg) hg hfirst hgap
  have hthird := mul_lower (lower*gap*gap) (1/2)
    (current*(previous-current)*(previous-current)) (1/(2*previous*previous))
    (Rat.mul_nonneg (Rat.mul_nonneg hl hg) hg) (by decide +kernel) hsecond hi.2
  rw [factor_quotient previous current (by grind)]
  exact hthird

def factorExponent (N T L : Nat) : Nat := 405+2*bitLength T+2*bitLength N+2*L

theorem source_factor_lower (N T L i : Nat) (hN : 0<N) (hT : 0<T) (hi : i<N) :
    radius (factorExponent N T L)≤factor (previousY N T L i) (literalSourceY N T L i) := by
  rw [literalSourceY_eq]
  have hp := previousY_positive N T L i hN hT (by omega)
  have hu := previousY_le_one N T L i hN hT hi
  have hc := sourceY_lower N T L i hN hT hi
  have hg := source_gap_lower N T L i hN hT hi
  have h := factor_lower_from_gap _ _ (radius 122) (radius (gapExponent N T L))
    hp hu (radius_nonneg _) (radius_nonneg _) hc hg
  rw [←fixed_projection_bounds.2.2.2,←radius_add,←radius_add,←radius_add] at h
  rw [show factorExponent N T L=122+gapExponent N T L+gapExponent N T L+1 by
    unfold factorExponent gapExponent; omega]
  exact h

def toleranceExponent (N T L : Nat) : Nat := 620+bitLength T+bitLength N+L

theorem tolerance_lower (N T L : Nat) (hN : 0<N) (hT : 0<T) :
    radius (toleranceExponent N T L)≤tolerance N T L := by
  have ht := reciprocal_nat_lower T hT
  have hn := reciprocal_nat_lower N hN
  have h1 := mul_lower (radius 600) (radius 20) nu ((1:Rat)/1000000)
    (radius_nonneg _) (radius_nonneg _) (Rat.le_refl) fixed_projection_bounds.2.2.1
  have h2 := mul_lower (radius 600*radius 20) (radius (bitLength T))
    (nu*((1:Rat)/1000000)) (1/(T:Rat))
    (Rat.mul_nonneg (radius_nonneg _) (radius_nonneg _)) (radius_nonneg _) h1 ht
  have h3 := mul_lower (radius 600*radius 20*radius (bitLength T)) (radius (bitLength N))
    (nu*((1:Rat)/1000000)*(1/(T:Rat))) (1/(N:Rat))
    (Rat.mul_nonneg (Rat.mul_nonneg (radius_nonneg _) (radius_nonneg _)) (radius_nonneg _))
    (radius_nonneg _) h2 hn
  have h4 := Rat.mul_le_mul_of_nonneg_right h3 (radius_nonneg L)
  rw [←radius_add,←radius_add,←radius_add,←radius_add] at h4
  have he : nu*((1:Rat)/1000000)*(1/(T:Rat))*(1/(N:Rat))*radius L=tolerance N T L := by
    unfold tolerance radius power
    simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev]
    grind
  rw [he] at h4
  exact h4

def productExponent (N T L : Nat) : Nat := 1025+3*bitLength T+3*bitLength N+3*L

theorem factor_tolerance_lower (N T L i : Nat) (hN : 0<N) (hT : 0<T) (hi : i<N) :
    radius (productExponent N T L)≤
      factor (previousY N T L i) (literalSourceY N T L i)*tolerance N T L := by
  have h := mul_lower (radius (factorExponent N T L)) (radius (toleranceExponent N T L))
    (factor (previousY N T L i) (literalSourceY N T L i)) (tolerance N T L)
    (radius_nonneg _) (radius_nonneg _) (source_factor_lower N T L i hN hT hi)
    (tolerance_lower N T L hN hT)
  rw [←radius_add] at h
  rw [show productExponent N T L=factorExponent N T L+toleranceExponent N T L by
    unfold productExponent factorExponent toleranceExponent; omega]
  exact h

theorem rounding_scale_of_lower (f tol : Rat) (k bits : Nat)
    (hf : 0<f) (hlower : radius k≤f*tol) (hbits : k+3≤bits) :
    3/((2:Rat)^bits*f)<tol := by
  have hm := radius_mono (k+3) bits hbits
  have hrpos := radius_pos k
  have hstep : radius (k+3)=radius k/8 := by
    rw [show k+3=((k+1)+1)+1 by omega,
      radius_successor,radius_successor,radius_successor]
    grind
  have hm3 := Rat.mul_le_mul_of_nonneg_left hm (show (0:Rat)≤3 by decide)
  have hsmall : 3*radius bits<f*tol := by
    rw [hstep] at hm3
    grind
  have hs := Rat.mul_lt_mul_of_pos_right hsmall (inverse_positive f hf)
  have hfnz : f≠0 := by grind
  have herr : (3*radius bits)*(1/f)=3/((2:Rat)^bits*f) := by
    unfold radius power
    simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev]
    rw [Rat.mul_assoc,Rat.mul_comm (((2:Rat)^bits)⁻¹) (f⁻¹)]
  have hcancel : (f*tol)*(1/f)=tol := by
    simp only [Rat.div_def,Rat.one_mul]
    rw [Rat.mul_comm f tol,Rat.mul_assoc,Rat.mul_inv_cancel f hfnz,Rat.mul_one]
  rw [herr,hcancel] at hs
  exact hs

/-- The literal initial precision already dominates the derived factor/error
budget. It is linear in the original target/source/compression bit sizes. -/
theorem initialBits_sufficient (N T L : Nat) :
    productExponent N T L+3≤initialBits T N L := by
  unfold productExponent initialBits
  omega

theorem source_initial_error (N T L i : Nat) (wanted : Rat)
    (hN : 0<N) (hT : 0<T) (hi : i<N) (hw : 0≤wanted)
    (hq : factor (previousY N T L i) (literalSourceY N T L i)*wanted≤1) :
    let f := factor (previousY N T L i) (literalSourceY N T L i)
    let rho := floorSqrt (f*wanted) (initialBits T N L)
    0≤wanted-rho*rho/f ∧ wanted-rho*rho/f<tolerance N T L := by
  have hf : 0<factor (previousY N T L i) (literalSourceY N T L i) := by
    rw [literalSourceY_eq]
    exact SourceTargetBounds.factor_positive _ _
      (sourceY_bounds N T L i hN hT hi).1 (sourceY_below_previous N T L i hN hT hi)
  have he := initial_curvature_error _ wanted (initialBits T N L) hf hw hq
  have hs := rounding_scale_of_lower _ (tolerance N T L)
    (productExponent N T L) (initialBits T N L) hf
    (factor_tolerance_lower N T L i hN hT hi) (initialBits_sufficient N T L)
  exact ⟨he.1,by grind⟩

theorem indexed_initial_errors (N T L : Nat) (weights : List Nat)
    (hN : 0<N) (hT : 0<T) (i : Nat) (hi : i+weights.length≤N)
    (hv : SourceTargetBounds.ValidBounds (previousY N T L i)
      (targets nu T (indexedSources N T L i weights))) :
    Errors (previousY N T L i) (initialBits T N L) (tolerance N T L)
      (targets nu T (indexedSources N T L i weights)) := by
  induction weights generalizing i with
  | nil => trivial
  | cons w ws ih =>
    let ts := targets nu T (indexedSources N T L (i+1) ws)
    let r : Target := ⟨⟨literalSourceY N T L i,w⟩,requested nu T ⟨literalSourceY N T L i,w⟩ ts⟩
    change SourceTargetBounds.ValidBounds (previousY N T L i) (r::ts) at hv
    change Errors (previousY N T L i) (initialBits T N L) (tolerance N T L) (r::ts)
    constructor
    · exact source_initial_error N T L i r.wanted hN hT
        (by simp only [List.length_cons] at hi; omega) hv.2.1 hv.2.2.1
    · have htail := hv.2.2.2
      change SourceTargetBounds.ValidBounds (literalSourceY N T L i) ts at htail
      rw [literalSourceY_eq,←previousY_succ] at htail
      have he := ih (i+1) (by simp only [List.length_cons] at hi; omega) htail
      rw [previousY_succ,←literalSourceY_eq] at he
      exact he

theorem initial_errors (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hsum : weights.sum=3*T) :
    Errors rootY (initialBits T weights.length L) (tolerance weights.length T L)
      (targets nu T (weightedSources T L weights)) := by
  have hv := weightedSources_valid_bounds T L weights hN hT hsum
  have h := indexed_initial_errors weights.length T L weights hN hT 0 (by omega) hv
  simpa only [previousY,↓reduceIte,weightedSources] using h

/-- On every valid nonempty positive balanced source input, the original
loop accepts at its first attempt. This is a symbolic uniform proof; the huge
rounded integers and the final body need not be evaluated as a test. -/
theorem initial_accepts (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hsum : weights.sum=3*T)
    (hw : ∀w, w∈weights → 0<w) :
    accept rootY (initialBits T weights.length L) (tolerance weights.length T L)
      (targets nu T (weightedSources T L weights))=true := by
  have hv := weightedSources_valid_bounds T L weights hN hT hsum
  have he := initial_errors T L weights hN hT hsum
  have ho := weightedSources_ordered T L weights hN hT
  have hp := weightedSources_positive T L weights hw
  exact accept_complete _ _ _ _ hv he
    (targets_wanted_above nu T rootY _ _ nu_positive hT hp ho
      (tolerance_lt_mass weights.length T L hN hT))

theorem retry_first (y tol : Rat) (rs : List Target) (bits fuel : Nat)
    (ha : accept y bits tol rs=true) : retry y tol rs bits fuel=some bits := by
  cases fuel <;> simp only [retry,ha,↓reduceIte]

theorem precisionSearch_initial (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hsum : weights.sum=3*T)
    (hw : ∀w, w∈weights → 0<w) :
    precisionSearch rootY (tolerance weights.length T L)
      (targets nu T (weightedSources T L weights)) (initialBits T weights.length L)=
      some (initialBits T weights.length L) :=
  retry_first _ _ _ _ _ (initial_accepts T L weights hN hT hsum hw)

end ConvexUnfolding.SectionC.SourcePrecisionBudget
