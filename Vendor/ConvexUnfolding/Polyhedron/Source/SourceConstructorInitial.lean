module

public import ConvexUnfolding.Polyhedron.Source.SourceConstructor
public import ConvexUnfolding.Polyhedron.Source.SourcePrecisionBudget

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
The original literal initial precision suffices on every valid source input.
This specializes the proved complete constructor, without changing its first-
success retry algorithm or replacing any source arithmetic. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceConstructorInitial
open Lean.Grind
open SourceConstructor SourcePrecisionBudget SourceFinitePrecision
  LiteralBodyCertificate AnalyticCircuit PointwiseSpatialArea PointwiseEvaluation

theorem sourceSearch_initial (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    sourceSearch T L weights=some (initialBits T weights.length L) :=
  precisionSearch_initial T L weights hN hT hs hw

/-- All returned geometry and area guarantees hold at the exact original
precision 2048+8 bitLength(T)+8 bitLength(N)+8L. No retry is required. -/
theorem source_constructor_initial_spatial (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    let bits := initialBits T weights.length L
    ∃ cert, construct T L weights=some (bits,cert) ∧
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
  obtain ⟨bits,cert,hc,hsearch,hlen,hpos,hcheck,hsem,hspatial⟩ :=
    source_constructor_spatial T L weights hN hT hw hs
  have hfirst := sourceSearch_initial T L weights hN hT hw hs
  have hb : bits=initialBits T weights.length L := Option.some.inj (hsearch.symm.trans hfirst)
  subst bits
  exact ⟨cert,hc,hlen,hpos,hcheck,hsem,hspatial⟩

open Std PointwiseAreaTransfer ConvexUnfolding.RationalTriangleTransfer
variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem source_constructor_initial_field_spatial (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    let bits := initialBits T weights.length L
    ∃ cert, construct T L weights=some (bits,cert) ∧
      (sourceFan T L weights bits).length=2*weights.length+1 ∧
      checkBody (sourceFan T L weights bits)=some cert ∧
      SemanticBounds (sourceFan T L weights bits) cert ∧
      ∀ s, InDomain cert.domain (s*s) →
        ∀ f, f∈sourceFan T L weights bits →
          0<embed (K:=K) (value (s*s) (physicalArea f)) ∧
          IsFieldSpatialArea s f (embed (K:=K) (value (s*s) (physicalArea f))) ∧
          ∀ A : K, IsFieldSpatialArea s f A → A=embed (value (s*s) (physicalArea f)) := by
  obtain ⟨cert,hc,hlen,_,hcheck,hsem,hspatial⟩ := source_constructor_initial_spatial T L weights hN hT hw hs
  refine ⟨cert,hc,hlen,hcheck,hsem,?_⟩
  intro s hu f hf
  have h := hspatial s hu f hf
  exact spatial_area_transfer s f _ h.2.2.1 h.2.2.2.1

end ConvexUnfolding.SectionC.SourceConstructorInitial
