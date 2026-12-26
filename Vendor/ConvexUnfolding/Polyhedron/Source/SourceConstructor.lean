module

public import ConvexUnfolding.Polyhedron.Source.SourceFinitePrecision
public import ConvexUnfolding.Polyhedron.Source.SourcePlacementInputs
public import ConvexUnfolding.Polyhedron.PointwiseAreaTransfer

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
The actual source input, indexed placement, backward target pass, first-success
integer-root rounding loop, affine heights, independent planes and body
certificate are composed. Valid positive balanced integer input is the only
premise; no ordering, rounding, plane-separation or certificate field is assumed. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceConstructor
open Lean.Grind
open SourceTargets SourceTargetBounds SourceFinitePrecision SourcePlacementInputs
  SourceHeightCompiler SourceReferenceGradients SourceFanGeometry SourcePlacement
  LiteralBodyCertificate AnalyticCircuit PointwiseSpatialArea PointwiseEvaluation

def inputValid (T : Nat) (weights : List Nat) : Bool :=
  decide (0<T) && (decide (0<weights.length) &&
    (weights.all (fun w => decide (0<w)) && decide (weights.sum=3*T)))

def sourceTargets (T L : Nat) (weights : List Nat) : List Target :=
  targets nu T (weightedSources T L weights)

def sourceSearch (T L : Nat) (weights : List Nat) : Option Nat :=
  precisionSearch rootY (tolerance weights.length T L) (sourceTargets T L weights)
    (initialBits T weights.length L)

def sourceReliefs (T L : Nat) (weights : List Nat) (bits : Nat) : List Input :=
  roundedInputs rootY bits (sourceTargets T L weights)

def sourceHeights (T L : Nat) (weights : List Nat) (bits : Nat) : List Sample :=
  heightSamples (rootY,0) (sourceReliefs T L weights bits)

def sourceFan (T L : Nat) (weights : List Nat) (bits : Nat) : List LiteralStellarBirth.EFacet :=
  let ps := sourceHeights T L weights bits
  fan (flatRoot rootY) (firstGradient (rootY,0) ps) (tailGradients (rootY,0) ps)

/-- Both returned values are data: the first accepted precision and the actual
computed body certificate. The full emitted body is sourceFan at that precision. -/
def construct (T L : Nat) (weights : List Nat) : Option (Nat×Certificate) :=
  if inputValid T weights=true then do
    let bits ← sourceSearch T L weights
    let cert ← checkBody (sourceFan T L weights bits)
    return (bits,cert)
  else none

theorem valid_input_checked (T : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w)
    (hs : weights.sum=3*T) : inputValid T weights=true := by
  simp only [inputValid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨hT,hN,by intro w hwm; exact hw w hwm,hs⟩

theorem sourceTargets_length (T L : Nat) (weights : List Nat) :
    (sourceTargets T L weights).length=weights.length := by
  have h := congrArg List.length (targets_items nu T (weightedSources T L weights))
  simpa only [sourceTargets,List.length_map,weightedSources_length] using h

theorem sourceReliefs_length (T L : Nat) (weights : List Nat) (bits : Nat) :
    (sourceReliefs T L weights bits).length=weights.length := by
  simp only [sourceReliefs,roundedInputs_length,sourceTargets_length]

theorem sourceHeights_length (T L : Nat) (weights : List Nat) (bits : Nat) :
    (sourceHeights T L weights bits).length=weights.length := by
  simp only [sourceHeights,heightSamples_length,sourceReliefs_length]

theorem sourceFan_length (T L : Nat) (weights : List Nat) (bits : Nat) :
    (sourceFan T L weights bits).length=2*weights.length+1 := by
  simp only [sourceFan,fan_length,tailGradients_length,sourceHeights_length]

/-- The actual source rounding search terminates, retains first-success
semantics on the exact initial/+16 grid, and returns strictly positive actual
reliefs and the proved initial-curvature errors. -/
theorem sourceSearch_success (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    ∃ bits, sourceSearch T L weights=some bits ∧
      accept rootY bits (tolerance weights.length T L) (sourceTargets T L weights)=true ∧
      Errors rootY bits (tolerance weights.length T L) (sourceTargets T L weights) ∧
      (∀r, r∈sourceReliefs T L weights bits → 0<r.2) ∧
      ∃ k, k≤retryCount (requiredPrecision rootY (tolerance weights.length T L) (sourceTargets T L weights)) ∧
        bits=initialBits T weights.length L+16*k ∧
        ∀ j, j<k → accept rootY (initialBits T weights.length L+16*j)
          (tolerance weights.length T L) (sourceTargets T L weights)=false := by
  apply precisionSearch_success rootY (tolerance weights.length T L)
    (sourceTargets T L weights) (initialBits T weights.length L)
  · exact weightedSources_valid_bounds T L weights hN hT hs
  · exact tolerance_positive weights.length T L hN hT
  · exact targets_wanted_above nu T rootY (tolerance weights.length T L)
      (weightedSources T L weights) nu_positive hT (weightedSources_positive T L weights hw)
      (weightedSources_ordered T L weights hN hT) (tolerance_lt_mass weights.length T L hN hT)

/-- Complete actual source-fan construction and positive unique spatial area.
Every analytic-domain, first-jet, ordinary-geometry and precision-success fact
is derived from valid integer input. Each source uses only two independent
planes, and the literal output contains exactly 2N+1 faces. -/
theorem source_constructor_spatial (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    ∃ bits cert, construct T L weights=some (bits,cert) ∧
      sourceSearch T L weights=some bits ∧
      (sourceFan T L weights bits).length=2*weights.length+1 ∧
      (∀r, r∈sourceReliefs T L weights bits → 0<r.2) ∧
      checkBody (sourceFan T L weights bits)=some cert ∧
      SemanticBounds (sourceFan T L weights bits) cert ∧
      ∀ s, InDomain cert.domain (s*s) →
        ∀ f, f∈sourceFan T L weights bits →
          PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
          (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
          0<value (s*s) (physicalArea f) ∧
          IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
          ∀ A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  obtain ⟨bits,hsearch,haccept,herrors,hpositive,hfirst⟩ := sourceSearch_success T L weights hN hT hw hs
  obtain ⟨cert,hc,hsem,hspatial⟩ := rounded_source_spatial_certificate nu T rootY bits
    (tolerance weights.length T L) (weightedSources T L weights) nu_positive hT
    (weightedSources_positive T L weights hw) (weightedSources_ordered T L weights hN hT)
    (tolerance_lt_mass weights.length T L hN hT) herrors
  have hv := valid_input_checked T weights hN hT hw hs
  refine ⟨bits,cert,?_,hsearch,sourceFan_length T L weights bits,hpositive,hc,hsem,hspatial⟩
  have hc' : checkBody (sourceFan T L weights bits)=some cert := hc
  simp [construct,hv,hsearch,hc']

open Std PointwiseAreaTransfer ConvexUnfolding.RationalTriangleTransfer
variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The returned rational area is unique among every nonnegative candidate
in an arbitrary ordered extension field, including irrational candidates. -/
theorem source_constructor_field_spatial (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    ∃ bits cert, construct T L weights=some (bits,cert) ∧
      (sourceFan T L weights bits).length=2*weights.length+1 ∧
      checkBody (sourceFan T L weights bits)=some cert ∧
      SemanticBounds (sourceFan T L weights bits) cert ∧
      ∀ s, InDomain cert.domain (s*s) →
        ∀ f, f∈sourceFan T L weights bits →
          0<embed (K:=K) (value (s*s) (physicalArea f)) ∧
          IsFieldSpatialArea s f (embed (K:=K) (value (s*s) (physicalArea f))) ∧
          ∀ A : K, IsFieldSpatialArea s f A → A=embed (value (s*s) (physicalArea f)) := by
  obtain ⟨bits,cert,hc,_,hlen,_,hcheck,hsem,hspatial⟩ := source_constructor_spatial T L weights hN hT hw hs
  refine ⟨bits,cert,hc,hlen,hcheck,hsem,?_⟩
  intro s hu f hf
  have h := hspatial s hu f hf
  exact spatial_area_transfer s f _ h.2.2.1 h.2.2.2.1

end ConvexUnfolding.SectionC.SourceConstructor
