module

public import ConvexUnfolding.Polyhedron.Generator.CyclicHistory
public import ConvexUnfolding.Polyhedron.Seed.MacroSeedInputSafety
public import ConvexUnfolding.Polyhedron.MacroRawStellarConstruction
public import ConvexUnfolding.Polyhedron.PointwiseAreaTransfer

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
The literal interpreter with explicit cyclic parent order inherits the same
proved fixed macro and the same computed positive spatial-area certificate.
Seed regularity is derived backward from this interpreter's actual outputs. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.CyclicSpatialArea
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open CircuitProgram LiteralStellarBirth LiteralBodyCertificate
  StellarOrientation AnalyticCircuit PointwiseEvaluation PointwiseSpatialArea
  MacroSeedInputSafety MacroRawStellarConstruction CyclicHistory

theorem history_spatial_area (s : Rat) (fs : List EFacet) (ss : List Action)
    (out : List EFacet) (cert : Certificate)
    (hf : ∀ f, f∈fs → PointwiseStellarAlgebra.Good s (f.value (s*s)))
    (ho : CyclicHistory.history fs ss=some out) (hc : checkBody out=some cert)
    (hu : InDomain cert.domain (s*s)) :
    ∀ f, f∈out →
      PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
      (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
      0<value (s*s) (physicalArea f) ∧
      IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
      ∀ A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  have hd := body_defined out cert hc (s*s) hu
  have hg := CyclicHistory.history_pointwise s fs ss out hf ho hd
  intro f hfm
  have hgood := hg f hfm
  obtain ⟨heval,hpos⟩ := body_area_positive out cert hc (s*s) hu f hfm
  have harea := PointwiseEvaluation.physicalArea_value f (s*s)
  have hsquare := PointwiseStellarAlgebra.spatial_area_square s (f.value (s*s)) hgood
  have hpos' : 0<PointwiseStellarAlgebra.area (f.value (s*s))/2 := by rw [←harea]; exact hpos
  refine ⟨hgood,heval,hpos,?_,?_⟩
  · change 0≤value (s*s) (physicalArea f) ∧ _
    constructor
    · exact Rat.le_of_lt hpos
    · rw [harea,hsquare]
      grind
  · intro A hA
    rw [harea]
    exact PointwiseStellarAlgebra.spatial_area_unique s (f.value (s*s)) hgood hpos' A hA.1 hA.2

theorem checked_macro_spatial_area (s : Rat) (env : List Node) (ss : List Action)
    (out : List EFacet) (cert : Certificate)
    (hr : run [] MacroCircuitData.program=some env)
    (ho : CyclicHistory.history (MacroCircuitLift.facets env) ss=some out)
    (hc : checkBody out=some cert) (hu : InDomain cert.domain (s*s)) :
    ∀ f, f∈out →
      PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
      (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
      0<value (s*s) (physicalArea f) ∧
      IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
      ∀ A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  have hsafe := checked_seed_safety (MacroCircuitLift.facets env) ss out cert ho hc (s*s) hu
  exact history_spatial_area s (MacroCircuitLift.facets env) ss out cert
    (macro_seed_good_from_safety s env hr hsafe.1 hsafe.2) ho hc hu

theorem macro_spatial_body (ss : List Action)
    (hi : CyclicHistory.indicesAccepted 24 ss=true)
    (hb : ∀ a, a∈ss → PositiveBirth a.birth) :
    ∃ env : List Node, ∃ out : List EFacet, ∃ cert : Certificate,
      run [] MacroCircuitData.program=some env ∧
      CyclicHistory.history (MacroCircuitLift.facets env) ss=some out ∧
      out.length=24+2*ss.length ∧ checkBody out=some cert ∧ SemanticBounds out cert ∧
      ∀ s, InDomain cert.domain (s*s) →
        ∀ f, f∈out →
          PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
          (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
          0<value (s*s) (physicalArea f) ∧
          IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
          ∀ A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  obtain ⟨env,hr,hjets,hgood⟩ := macro_execution
  have hi' : CyclicHistory.indicesAccepted (MacroCircuitLift.facets env).length ss=true := by
    rw [macro_facet_count]
    exact hi
  obtain ⟨out,ho,hlen⟩ := CyclicHistory.history_exists (MacroCircuitLift.facets env) ss hi'
  obtain ⟨cert,hc,hsem⟩ := CyclicHistory.history_certificate (MacroCircuitLift.facets env) ss out hgood hb ho
  rw [macro_facet_count] at hlen
  exact ⟨env,out,cert,hr,ho,hlen,hc,hsem,fun s hu => checked_macro_spatial_area s env ss out cert hr ho hc hu⟩

open Std PointwiseAreaTransfer ConvexUnfolding.RationalTriangleTransfer
variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem checked_macro_field_spatial_area (s : Rat) (env : List Node) (ss : List Action)
    (out : List EFacet) (cert : Certificate)
    (hr : run [] MacroCircuitData.program=some env)
    (ho : CyclicHistory.history (MacroCircuitLift.facets env) ss=some out)
    (hc : checkBody out=some cert) (hu : InDomain cert.domain (s*s)) :
    ∀ f, f∈out →
      0<embed (K:=K) (value (s*s) (physicalArea f)) ∧
      IsFieldSpatialArea s f (embed (K:=K) (value (s*s) (physicalArea f))) ∧
      ∀ A : K, IsFieldSpatialArea s f A → A=embed (value (s*s) (physicalArea f)) := by
  intro f hf
  have h := checked_macro_spatial_area s env ss out cert hr ho hc hu f hf
  exact spatial_area_transfer s f _ h.2.2.1 h.2.2.2.1

end ConvexUnfolding.SectionC.CyclicSpatialArea
