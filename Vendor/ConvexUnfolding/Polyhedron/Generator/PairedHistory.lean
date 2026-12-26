module

public import ConvexUnfolding.Polyhedron.Generator.KeyedInterpreter

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
Labels and literal arithmetic payloads execute in one state. Their projections
are proved to be the independently checked label replay and cyclic Expr
history; neither correspondence is stored as a correctness field. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.PairedHistory
open ExprSafety LiteralStellarBirth LiteralStellarHistory HistoryPlan CyclicHistory
open KeyedInterpreter (Operation)
open StellarHistoryJet (Birth)

structure Cell where
  labels : Labels
  facet : EFacet

def children (t : Labels) (v : Nat) (f : EFacet) (b : Birth) : List Cell :=
  [⟨(t.2.1,t.2.2,v),⟨f.p1,f.p2,birthPoint f b,(side0 f b).normal⟩⟩,
   ⟨(t.2.2,t.1,v),⟨f.p2,f.p0,birthPoint f b,(side1 f b).normal⟩⟩,
   ⟨(t.1,t.2.1,v),⟨f.p0,f.p1,birthPoint f b,(side2 f b).normal⟩⟩]

@[simp] theorem children_labels (t : Labels) (v : Nat) (f : EFacet) (b : Birth) :
    (children t v f b).map Cell.labels=HistoryPlan.children t v := rfl

@[simp] theorem children_facets (t : Labels) (v : Nat) (f : EFacet) (b : Birth) :
    (children t v f b).map Cell.facet=LiteralStellarHistory.split f b := rfl

def step (cs : List Cell) (o : Operation) : Option (List Cell) := do
  let c ← cs[o.address.facetIndex]?
  if rotateLabels o.address.turn c.labels=o.address.parent then
    return cs.take o.address.facetIndex ++
      children o.address.parent o.address.vertex (rotate o.address.turn c.facet) o.birth ++
      cs.drop (o.address.facetIndex+1)
  else none

def history : List Cell → List Operation → Option (List Cell)
  | cs,[] => some cs
  | cs,o::os => do history (←step cs o) os

theorem step_labels (cs out : List Cell) (o : Operation) (h : step cs o=some out) :
    labelStep (cs.map Cell.labels) o.address=some (out.map Cell.labels) := by
  unfold step at h
  obtain ⟨c,hget,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next he =>
    cases Option.some.inj h
    simp [labelStep,List.getElem?_map,hget,he]
  next he => contradiction

theorem step_facets (cs out : List Cell) (o : Operation) (h : step cs o=some out) :
    CyclicHistory.step (cs.map Cell.facet) o.action=some (out.map Cell.facet) := by
  unfold step at h
  obtain ⟨c,hget,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next he =>
    cases Option.some.inj h
    simp [CyclicHistory.step,KeyedInterpreter.Operation.action,List.getElem?_map,hget]
  next he => contradiction

theorem history_labels (cs out : List Cell) (os : List Operation)
    (h : history cs os=some out) :
    labelRun (cs.map Cell.labels) (os.map Operation.address)=some (out.map Cell.labels) := by
  induction os generalizing cs with
  | nil => cases Option.some.inj h; rfl
  | cons o os ih =>
    unfold history at h
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp h
    simp only [List.map_cons,labelRun,step_labels cs mid o hm]
    exact ih mid ho

theorem history_facets (cs out : List Cell) (os : List Operation)
    (h : history cs os=some out) :
    CyclicHistory.history (cs.map Cell.facet) (os.map Operation.action)=some (out.map Cell.facet) := by
  induction os generalizing cs with
  | nil => cases Option.some.inj h; rfl
  | cons o os ih =>
    unfold history at h
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp h
    simp only [List.map_cons,CyclicHistory.history,step_facets cs mid o hm]
    exact ih mid ho

theorem step_exists (cs : List Cell) (outLabels : List Labels) (o : Operation)
    (h : labelStep (cs.map Cell.labels) o.address=some outLabels) :
    ∃ out, step cs o=some out ∧ out.map Cell.labels=outLabels := by
  unfold labelStep at h
  obtain ⟨t,hget,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hget
  have hi' : o.address.facetIndex<cs.length := by simpa only [List.length_map] using hi
  let c := cs[o.address.facetIndex]
  have hc : cs[o.address.facetIndex]?=some c := List.getElem?_eq_getElem hi'
  have ht : c.labels=t := by
    simpa only [List.getElem?_map,hc,Option.map_some,Option.some.injEq] using hget
  split at h
  next he =>
    let out := cs.take o.address.facetIndex ++
      children o.address.parent o.address.vertex (rotate o.address.turn c.facet) o.birth ++
      cs.drop (o.address.facetIndex+1)
    have ho : step cs o=some out := by simp [step,hc,ht,he,out]
    refine ⟨out,ho,?_⟩
    have hp := step_labels cs out o ho
    have horig : labelStep (cs.map Cell.labels) o.address=some outLabels := by
      simp only [labelStep,List.getElem?_map,hc,Option.map_some]
      simpa [ht,he] using h
    exact Option.some.inj (hp.symm.trans horig)
  next he => contradiction

/-- A successful checked label plan constructs the actual paired arithmetic
execution, whose two projections are fixed by the preceding theorems. -/
theorem history_exists (cs : List Cell) (outLabels : List Labels) (os : List Operation)
    (h : labelRun (cs.map Cell.labels) (os.map Operation.address)=some outLabels) :
    ∃ out, history cs os=some out ∧ out.map Cell.labels=outLabels := by
  induction os generalizing cs with
  | nil =>
    have he : cs.map Cell.labels=outLabels := Option.some.inj h
    exact ⟨cs,rfl,he⟩
  | cons o os ih =>
    simp only [List.map_cons,labelRun] at h
    obtain ⟨midLabels,hm,ho⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨mid,hmid,hlabels⟩ := step_exists cs midLabels o hm
    have htail : labelRun (mid.map Cell.labels) (os.map Operation.address)=some outLabels := by
      rw [hlabels]
      exact ho
    obtain ⟨out,hout,hl⟩ := ih mid htail
    exact ⟨out,by simp [history,hmid,hout],hl⟩

end ConvexUnfolding.SectionC.PairedHistory
