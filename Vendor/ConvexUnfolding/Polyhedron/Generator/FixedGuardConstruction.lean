module

public import ConvexUnfolding.Polyhedron.Generator.GuardPlanCertified
public import ConvexUnfolding.Polyhedron.Generator.CyclicSpatialArea

/-!
# The actual fixed guard and baseline history has computed area certificates

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

Thirteen unchanged guards contribute 884 births. The three baseline births
give 887 fixed births in total. Their actual current-parent indices, cyclic
corner order and positive barycentrics are proved from the finite template
data; none is a hypothesis of this construction theorem. Arbitrary individual
reliefs include the literal signed lower and perturbed active-guard reliefs.
The variable source-plane patch and global convexity/unfolding remain separate.
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.FixedGuardConstruction
open CircuitProgram LiteralStellarBirth LiteralBodyCertificate
  AnalyticCircuit PointwiseEvaluation PointwiseSpatialArea
  CyclicHistory CyclicSpatialArea HistoryPlan FixedGuardData

/-- Exact relief schedule of the thirteen fixed guard batches, including the
two active upper-guard perturbations. The final three entries are the actual
baseline reliefs supplied by the reference constructor. Their values are
arbitrary for the index, barycentric and spatial-area theorem below. -/
def literalReliefs (upper lower epsilon parameter baseline0 baseline1 baseline2 : Rat)
    (k : Nat) : Rat :=
  if k<884 then
    let guardIndex := k/68
    let slot := k%68
    let rho := if guardIndex<4 then upper else -lower
    let correction := if guardIndex<2 then epsilon*parameter^(k+1) else 0
    rho*(templateReliefs[slot]?.getD 0+correction)
  else if k=884 then baseline0 else if k=885 then baseline1 else baseline2

/-- Successful actual macro and ordered literal history execution, a finite
computed common-domain certificate, and the unique positive physical spatial
area are all conclusions. There is no accepted-indices or barycentric premise. -/
theorem fixed_guard_baseline_spatial_body (relief : Nat → Rat) :
    ∃ env : List Node, ∃ out : List EFacet, ∃ cert : Certificate,
      run [] MacroCircuitData.program=some env ∧
      CyclicHistory.history (MacroCircuitLift.facets env) (fixedActions relief)=some out ∧
      out.length=1798 ∧ checkBody out=some cert ∧ SemanticBounds out cert ∧
      ∀ s, InDomain cert.domain (s*s) →
        ∀ f, f∈out →
          PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
          (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
          0<value (s*s) (physicalArea f) ∧
          IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
          ∀ A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  have h := macro_spatial_body (fixedActions relief)
    (fixed_actions_indices relief) (fixed_actions_positive relief)
  simpa only [fixed_actions_count] using h

/-- Inserting n source vertices shifts all lower-side vertex labels by n.
This is the literal reference constructor's allocation convention. -/
def sourceShift (n v : Nat) : Nat := if v<285 then v else v+n

theorem sourceShift_injective (n : Nat) : Function.Injective (sourceShift n) := by
  intro a b h
  unfold sourceShift at h
  split at h <;> split at h <;> omega

/-- The actual current-parent replay is valid for every declared source size;
its scalar arithmetic and facet indices are unaffected by this label shift. -/
theorem fixed_label_replay_all_source_sizes (n : Nat) :
    labelRun (macroLabels.map (mapLabels (sourceShift n)))
      ((plan.map Recipe.address).map (relabelAddress (sourceShift n)))=
      some (labels14.map (mapLabels (sourceShift n))) :=
  labelRun_relabel (sourceShift n) macroLabels labels14 (plan.map Recipe.address) plan_label_replay

open Lean.Grind Std PointwiseAreaTransfer ConvexUnfolding.RationalTriangleTransfer
variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The emitted area is unique among all nonnegative elements of an arbitrary
ordered extension field, including candidates that are not rational. -/
theorem fixed_guard_baseline_field_spatial_body (relief : Nat → Rat) :
    ∃ env : List Node, ∃ out : List EFacet, ∃ cert : Certificate,
      run [] MacroCircuitData.program=some env ∧
      CyclicHistory.history (MacroCircuitLift.facets env) (fixedActions relief)=some out ∧
      out.length=1798 ∧ checkBody out=some cert ∧ SemanticBounds out cert ∧
      ∀ s, InDomain cert.domain (s*s) →
        ∀ f, f∈out →
          0<embed (K:=K) (value (s*s) (physicalArea f)) ∧
          IsFieldSpatialArea s f (embed (K:=K) (value (s*s) (physicalArea f))) ∧
          ∀ A : K, IsFieldSpatialArea s f A → A=embed (value (s*s) (physicalArea f)) := by
  obtain ⟨env,out,cert,hr,ho,hlen,hc,hsem,_⟩ := fixed_guard_baseline_spatial_body relief
  exact ⟨env,out,cert,hr,ho,hlen,hc,hsem,fun s hu =>
    checked_macro_field_spatial_area s env (fixedActions relief) out cert hr ho hc hu⟩

end ConvexUnfolding.SectionC.FixedGuardConstruction
