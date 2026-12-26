module

public import ConvexUnfolding.Polyhedron.Generator.LookupAssociation

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
The complete keyed execution is derived from the paired history, exact initial
lookup association and fresh allocation. Its final payloads agree as Exprs. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.HistoryAssociation
open HistoryPlan KeyedInterpreter LabelTopology LookupAssociation
open PairedHistory (Cell)

theorem history_refines (state : State) (cs out : List Cell) (os : List Operation)
    (seen : List Nat) (hf : Frame state cs) (hs : Simple cs) (hu : Distinct cs)
    (hd : PointDomain state seen)
    (ha : (seen++os.map (fun o => o.address.vertex)).Nodup)
    (ho : PairedHistory.history cs os=some out) :
    ∃ last, KeyedInterpreter.history state os=some last ∧ Frame last out ∧
      Simple out ∧ Distinct out ∧ PointDomain last (seen++os.map (fun o => o.address.vertex)) := by
  induction os generalizing state cs seen with
  | nil =>
    cases Option.some.inj ho
    exact ⟨state,rfl,hf,hs,hu,by simpa using hd⟩
  | cons o os ih =>
    unfold PairedHistory.history at ho
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp ho
    have ha' : (seen++o.address.vertex::os.map (fun o => o.address.vertex)).Nodup := ha
    have hvnot : o.address.vertex∉seen := by
      intro hv
      have hcross := (List.pairwise_append.mp ha').2.2
      exact hcross o.address.vertex hv o.address.vertex (by simp) rfl
    have hvnone := (hd o.address.vertex).mpr hvnot
    obtain ⟨next,hn,hf',hs',hu'⟩ := step_refines state cs mid o hf hs hu hvnone hm
    have hd' := step_domain state next o seen hn hd
    have hat : ((seen++[o.address.vertex])++os.map (fun o => o.address.vertex)).Nodup := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using ha'
    obtain ⟨last,hl,hfl,hsl,hul,hdl⟩ := ih next mid (seen++[o.address.vertex]) hf' hs' hu' hd' hat ho
    refine ⟨last,by simp [KeyedInterpreter.history,hn,hl],hfl,hsl,hul,?_⟩
    simpa only [List.map_cons,List.append_assoc,List.cons_append,List.nil_append] using hdl

theorem readFaces_of_frame (state : State) (cs : List Cell) (hf : Frame state cs) :
    readFaces state (cs.map Cell.labels)=some (cs.map Cell.facet) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hh := hf.2 c (by simp)
    have ht : Frame state cs := ⟨hf.1,fun d hd => hf.2 d (by simp [hd])⟩
    simp [readFaces,hh,ih ht]

/-- The final independently keyed lookup emits precisely the expression
payloads of the cyclic list constructor, in that certified label order. -/
theorem keyed_emission_eq_list (state : State) (cs out : List Cell) (os : List Operation)
    (seen : List Nat) (hf : Frame state cs) (hs : Simple cs) (hu : Distinct cs)
    (hd : PointDomain state seen)
    (ha : (seen++os.map (fun o => o.address.vertex)).Nodup)
    (ho : PairedHistory.history cs os=some out) :
    ∃ last, KeyedInterpreter.history state os=some last ∧
      readFaces last (out.map Cell.labels)=some (out.map Cell.facet) ∧
      CyclicHistory.history (cs.map Cell.facet) (os.map Operation.action)=some (out.map Cell.facet) := by
  obtain ⟨last,hl,hf',_,_,_⟩ := history_refines state cs out os seen hf hs hu hd ha ho
  exact ⟨last,hl,readFaces_of_frame last out hf',PairedHistory.history_facets cs out os ho⟩

end ConvexUnfolding.SectionC.HistoryAssociation
