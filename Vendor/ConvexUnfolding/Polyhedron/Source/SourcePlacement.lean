module

public import ConvexUnfolding.Polyhedron.Source.SourceFanGeometry
public import ConvexUnfolding.Polyhedron.StellarOrientation

/-! Copyright (c) 2026 Robert D. Barish.
Apache-2.0. Exact source projection, compression and barycentric geometry from
the unchanged SectionA reference_family.insert_sources construction. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourcePlacement
open Lean.Grind
open ConvexUnfolding.RationalArea
open CircuitBounds DyadicBounds StellarOrientation
open StellarHistoryJet (Birth)

def delta : Rat := 1/(2:Rat)^120
def rootY : Rat := 1/2+delta
def centerY : Rat := delta*(1+delta)/(1+2*delta)

theorem fixed_center_bounds : 0<centerY ∧ centerY<rootY := by decide +kernel

def epsilon (T L : Nat) : Rat := 1/(1000000*(T:Rat)*(2:Rat)^L)

theorem epsilon_integer_denominator (T L : Nat) :
    epsilon T L=1/((1000000*T*2^L:Nat):Rat) := by
  simp only [epsilon,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]

theorem epsilon_bounds (T L : Nat) (hT : 0<T) :
    0<epsilon T L ∧ epsilon T L<1 := by
  have ht : 1≤(T:Rat) := by
    have h := Rat.natCast_le_natCast.mpr (show 1≤T by omega)
    simpa only [Rat.natCast_ofNat] using h
  have hp : 1≤(2:Rat)^L := power_one_le L
  have hh := Rat.mul_nonneg (show 0≤(T:Rat)-1 by grind)
    (show 0≤(2:Rat)^L-1 by grind)
  have hD : 1000000≤1000000*(T:Rat)*(2:Rat)^L := by grind
  have h := positive_inverse_bound (1000000*(T:Rat)*(2:Rat)^L) 1000000 (by decide) hD
  have hsmall : (1:Rat)/1000000<1 := by decide +kernel
  have hpositive := inverse_positive (1000000*(T:Rat)*(2:Rat)^L) (by grind)
  unfold epsilon
  exact ⟨hpositive,by have hh := h.2; grind⟩

/-- Exact y-coordinate of the point on the center-to-port segment. -/
def sourceY (N T L i : Nat) : Rat := centerY*(1-epsilon T L*((i:Rat)/(N:Rat)))

/-- Unfactored operation order of the inherited constructor's y expression. -/
def literalSourceY (N T L i : Nat) : Rat :=
  centerY+epsilon T L*((i:Rat)/(N:Rat))*(0-centerY)

theorem literalSourceY_eq (N T L i : Nat) : literalSourceY N T L i=sourceY N T L i := by
  unfold literalSourceY sourceY
  grind

def sourcePositions (N T L : Nat) : List (Rat×Rat) :=
  (List.range N).map fun i => (1/2,literalSourceY N T L i)

theorem sourcePositions_length (N T L : Nat) : (sourcePositions N T L).length=N := by
  simp only [sourcePositions,List.length_map,List.length_range]

theorem index_fraction (N i : Nat) (hN : 0<N) (hi : i<N) :
    0≤(i:Rat)/(N:Rat) ∧ (i:Rat)/(N:Rat)<1 := by
  have hn : 0<(N:Rat) := Rat.natCast_pos.mpr hN
  have hi0 : 0≤(i:Rat) := Rat.natCast_nonneg
  have hin : (i:Rat)<(N:Rat) := Rat.natCast_lt_natCast.mpr hi
  constructor
  · have hpos := inverse_positive (N:Rat) hn
    have hmul := Rat.mul_nonneg hi0 (Rat.le_of_lt hpos)
    grind
  · apply Rat.div_lt_iff hn |>.mpr
    grind

theorem sourceY_bounds (N T L i : Nat) (hN : 0<N) (hT : 0<T) (hi : i<N) :
    0<sourceY N T L i ∧ sourceY N T L i≤centerY := by
  have hc := fixed_center_bounds
  have he := epsilon_bounds T L hT
  have hf := index_fraction N i hN hi
  have hn := Rat.mul_nonneg (Rat.le_of_lt he.1) hf.1
  have hs := Rat.mul_lt_mul_of_pos_left hf.2 he.1
  have hp : 0<1-epsilon T L*((i:Rat)/(N:Rat)) := by grind
  have hpos := Rat.mul_pos hc.1 hp
  have hupper := Rat.mul_nonneg (Rat.le_of_lt hc.1) hn
  unfold sourceY
  grind

theorem sourceY_decreases (N T L i j : Nat) (hN : 0<N) (hT : 0<T) (hij : i<j) :
    sourceY N T L j<sourceY N T L i := by
  have hn : 0<(N:Rat) := Rat.natCast_pos.mpr hN
  have hq := inverse_positive (N:Rat) hn
  have hcast : (i:Rat)<(j:Rat) := Rat.natCast_lt_natCast.mpr hij
  have hfrac := Rat.mul_lt_mul_of_pos_right hcast hq
  have he := epsilon_bounds T L hT
  have hprod := Rat.mul_lt_mul_of_pos_left hfrac he.1
  have hc := fixed_center_bounds
  have hall := Rat.mul_lt_mul_of_pos_left hprod hc.1
  unfold sourceY
  grind

theorem sourceY_first (N T L : Nat) : sourceY N T L 0=centerY := by
  unfold sourceY
  grind

theorem sourceY_below_root (N T L i : Nat) (hN : 0<N) (hT : 0<T) (hi : i<N) :
    sourceY N T L i<rootY := by
  have hs := (sourceY_bounds N T L i hN hT hi).2
  have hc := fixed_center_bounds.2
  grind

def previousY (N T L i : Nat) : Rat :=
  if i=0 then rootY else sourceY N T L (i-1)

theorem sourceY_below_previous (N T L i : Nat) (hN : 0<N) (hT : 0<T) (hi : i<N) :
    sourceY N T L i<previousY N T L i := by
  unfold previousY
  split
  next hz => exact sourceY_below_root N T L i hN hT hi
  next hz => exact sourceY_decreases N T L (i-1) i hN hT (by omega)

/-- The actual center-line barycentric coefficients relative to the preceding
source and the two fixed roots. Relief is an independent input. -/
def birth (previousY currentY relief : Rat) : Birth :=
  ⟨currentY/previousY,(1-currentY/previousY)/2,(1-currentY/previousY)/2,relief⟩

theorem birth_positive (previousY currentY relief : Rat)
    (hy : 0<currentY) (hp : currentY<previousY) :
    PositiveBirth (birth previousY currentY relief) := by
  have hprev : 0<previousY := by grind
  have hinv := inverse_positive previousY hprev
  have hmul := Rat.mul_pos hy hinv
  have hratio : currentY/previousY<1 := (Rat.div_lt_iff hprev).mpr (by grind)
  unfold PositiveBirth birth
  grind

/-- The formula really reconstructs the actual projected center-line point;
positive coefficients are proved separately, not assumed by this identity. -/
theorem birth_coordinates (previousY currentY relief : Rat) (hp : previousY≠0) :
    (birth previousY currentY relief).b0*(1/2)+
      (birth previousY currentY relief).b2=1/2 ∧
    (birth previousY currentY relief).b0*previousY=currentY := by
  unfold birth
  grind

/-- Every actual indexed source position has strictly positive barycentric
coefficients, uniformly in the input target, source count and compression. -/
theorem actual_source_birth_positive (N T L i : Nat) (relief : Rat)
    (hN : 0<N) (hT : 0<T) (hi : i<N) :
    PositiveBirth (birth (previousY N T L i) (literalSourceY N T L i) relief) := by
  rw [literalSourceY_eq]
  exact birth_positive _ _ relief (sourceY_bounds N T L i hN hT hi).1
    (sourceY_below_previous N T L i hN hT hi)

end ConvexUnfolding.SectionC.SourcePlacement
