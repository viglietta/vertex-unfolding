module

public import ConvexUnfolding.Polyhedron.Generator.PairedHistory

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
Exact lookup and update facts for the independently keyed point/normal stores.
These statements concern literal Expr payloads, with no arithmetic quotient or
numerical equality replacing expression identity. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.DictionaryAlgebra
open ExprSafety LiteralStellarBirth LiteralStellarHistory HistoryPlan CyclicHistory
open KeyedInterpreter
open StellarHistoryJet (Birth)

theorem readFacet_some (state : State) (t : Labels) (f : EFacet) :
    readFacet state t=some f ↔
      state.points t.1=some f.p0 ∧ state.points t.2.1=some f.p1 ∧
      state.points t.2.2=some f.p2 ∧ state.normals t=some f.normal := by
  constructor
  · intro h
    unfold readFacet at h
    obtain ⟨p0,h0,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p2,h2,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨h0,h1,h2,hn⟩
  · rintro ⟨h0,h1,h2,hn⟩
    simp [readFacet,h0,h1,h2,hn]

theorem rotate_same (r : Turn) (t : Labels) : SameFace (rotateLabels r t) t := by
  cases r with
  | stay => exact same_refl t
  | once => exact (show ([t.2.1,t.2.2]++[t.1]).Perm ([t.1]++[t.2.1,t.2.2]) from List.perm_append_comm)
  | twice => exact (show ([t.2.2]++[t.1,t.2.1]).Perm ([t.1,t.2.1]++[t.2.2]) from List.perm_append_comm)

theorem readFacet_rotates (state : State) (t : Labels) (f : EFacet) (r : Turn)
    (hn : NormalExtensional state.normals) (h : readFacet state t=some f) :
    readFacet state (rotateLabels r t)=some (rotate r f) := by
  obtain ⟨h0,h1,h2,hz⟩ := (readFacet_some state t f).mp h
  have hnr := (hn (rotateLabels r t) t (rotate_same r t)).trans hz
  apply (readFacet_some _ _ _).mpr
  cases r with
  | stay => exact ⟨h0,h1,h2,hnr⟩
  | once => exact ⟨h1,h2,h0,hnr⟩
  | twice => exact ⟨h2,h0,h1,hnr⟩

def commit (state : State) (o : Operation) (f : EFacet) : State :=
  ⟨putPoint state.points o.address.vertex (birthPoint f o.birth),
    emitNormals state.normals o.address.parent o.address.vertex f o.birth⟩

theorem step_of_readFacet (state : State) (o : Operation) (f : EFacet)
    (h : readFacet state o.address.parent=some f) :
    KeyedInterpreter.step state o=some (commit state o f) := by
  obtain ⟨h0,h1,h2,hn⟩ := (readFacet_some _ _ _).mp h
  simp [KeyedInterpreter.step,commit,h0,h1,h2,hn]

theorem emitNormals_extensional (ns : Labels → Option E3) (t : Labels) (v : Nat)
    (f : EFacet) (b : Birth) (hn : NormalExtensional ns) :
    NormalExtensional (emitNormals ns t v f b) :=
  putNormal_extensional _ _ _ (putNormal_extensional _ _ _
    (putNormal_extensional _ _ _ (putNormal_extensional _ _ _ hn)))

theorem commit_extensional (state : State) (o : Operation) (f : EFacet)
    (hn : NormalExtensional state.normals) :
    NormalExtensional (commit state o f).normals := emitNormals_extensional _ _ _ _ _ hn

theorem readFacet_fresh (state : State) (t : Labels) (f : EFacet) (v : Nat)
    (h : readFacet state t=some f) (hv : state.points v=none) : v∉corners t := by
  obtain ⟨h0,h1,h2,_⟩ := (readFacet_some _ _ _).mp h
  intro hm
  simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl <;> simp_all

theorem children_contain (t : Labels) (v : Nat) (q : Labels) (hq : q∈HistoryPlan.children t v) :
    v∈corners q := by
  simp only [HistoryPlan.children,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl <;> simp [corners]

theorem fresh_not_child (t q : Labels) (v : Nat) (hv : v∉corners q)
    (c : Labels) (hc : c∈HistoryPlan.children t v) : ¬SameFace q c := by
  intro h
  exact hv ((same_mem h v).mpr (children_contain t v c hc))

theorem child_keys_separate (t : Labels) (v : Nat)
    (ht : (corners t).Nodup) (hv : v∉corners t) :
    ¬SameFace (t.2.1,t.2.2,v) (t.2.2,t.1,v) ∧
    ¬SameFace (t.2.1,t.2.2,v) (t.1,t.2.1,v) ∧
    ¬SameFace (t.2.2,t.1,v) (t.1,t.2.1,v) := by
  have hdistinct : t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2 := by
    have hh : (t.1≠t.2.1 ∧ t.1≠t.2.2) ∧ t.2.1≠t.2.2 := by simpa [corners] using ht
    exact ⟨hh.1.1,hh.1.2,hh.2⟩
  have hnew : v≠t.1 ∧ v≠t.2.1 ∧ v≠t.2.2 := by simpa [corners] using hv
  refine ⟨?_,?_,?_⟩
  · intro h
    have hm := (same_mem h t.2.1).mp (by simp [corners])
    simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at hm
    grind only
  · intro h
    have hm := (same_mem h t.2.2).mp (by simp [corners])
    simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at hm
    grind only
  · intro h
    have hm := (same_mem h t.2.2).mp (by simp [corners])
    simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at hm
    grind only

theorem emitNormals_child0 (ns : Labels → Option E3) (t : Labels) (v : Nat)
    (f : EFacet) (b : Birth) (ht : (corners t).Nodup) (hv : v∉corners t) :
    emitNormals ns t v f b (t.2.1,t.2.2,v)=some (side0 f b).normal := by
  obtain ⟨h01,h02,_⟩ := child_keys_separate t v ht hv
  simp only [emitNormals,putNormal,h01,h02,ite_false,same_refl,ite_true]

theorem emitNormals_child1 (ns : Labels → Option E3) (t : Labels) (v : Nat)
    (f : EFacet) (b : Birth) (ht : (corners t).Nodup) (hv : v∉corners t) :
    emitNormals ns t v f b (t.2.2,t.1,v)=some (side1 f b).normal := by
  have h12 := (child_keys_separate t v ht hv).2.2
  simp only [emitNormals,putNormal,h12,ite_false,same_refl,ite_true]

theorem emitNormals_child2 (ns : Labels → Option E3) (t : Labels) (v : Nat)
    (f : EFacet) (b : Birth) :
    emitNormals ns t v f b (t.1,t.2.1,v)=some (side2 f b).normal := by
  simp only [emitNormals,putNormal,same_refl,ite_true]

theorem emitNormals_outside (ns : Labels → Option E3) (t q : Labels) (v : Nat)
    (f : EFacet) (b : Birth) (hp : ¬SameFace q t) (hv : v∉corners q) :
    emitNormals ns t v f b q=ns q := by
  have h0 := fresh_not_child t q v hv (t.2.1,t.2.2,v) (by simp [HistoryPlan.children])
  have h1 := fresh_not_child t q v hv (t.2.2,t.1,v) (by simp [HistoryPlan.children])
  have h2 := fresh_not_child t q v hv (t.1,t.2.1,v) (by simp [HistoryPlan.children])
  simp only [emitNormals,putNormal,hp,h0,h1,h2,ite_false]

end ConvexUnfolding.SectionC.DictionaryAlgebra
