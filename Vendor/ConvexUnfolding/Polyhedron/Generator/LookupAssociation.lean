module

public import ConvexUnfolding.Polyhedron.Generator.LabelTopology

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
The independently keyed interpreter and paired list interpreter compute the
same literal parent/apex/normal expressions, and preserve that association. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.LookupAssociation
open ExprSafety LiteralStellarBirth HistoryPlan CyclicHistory KeyedInterpreter DictionaryAlgebra LabelTopology
open PairedHistory (Cell)

def Frame (state : State) (cs : List Cell) : Prop :=
  NormalExtensional state.normals ∧ ∀ c, c∈cs → readFacet state c.labels=some c.facet

def PointDomain (state : State) (seen : List Nat) : Prop :=
  ∀ v, state.points v=none ↔ v∉seen

theorem frame_fresh (state : State) (cs : List Cell) (v : Nat)
    (hf : Frame state cs) (hv : state.points v=none) : Fresh v cs := by
  intro c hc
  exact readFacet_fresh state c.labels c.facet v (hf.2 c hc) hv

theorem keep_point (points : Nat → Option E3) (v q : Nat) (new old : E3)
    (hq : points q=some old) (hv : points v=none) : putPoint points v new q=some old := by
  have hne : q≠v := by intro he; rw [he,hv] at hq; contradiction
  simp [putPoint,hne,hq]

theorem committed_retained (state : State) (o : Operation) (f g : EFacet) (q : Labels)
    (hg : readFacet state q=some g) (hv : state.points o.address.vertex=none)
    (hp : ¬SameFace q o.address.parent) : readFacet (commit state o f) q=some g := by
  obtain ⟨h0,h1,h2,hn⟩ := (readFacet_some _ _ _).mp hg
  apply (readFacet_some _ _ _).mpr
  refine ⟨keep_point _ _ _ _ _ h0 hv,keep_point _ _ _ _ _ h1 hv,
    keep_point _ _ _ _ _ h2 hv,?_⟩
  change emitNormals state.normals o.address.parent o.address.vertex f o.birth q=some g.normal
  rw [emitNormals_outside _ _ _ _ _ _ hp (readFacet_fresh _ _ _ _ hg hv)]
  exact hn

theorem committed_children (state : State) (o : Operation) (f : EFacet)
    (hf : readFacet state o.address.parent=some f)
    (ht : (corners o.address.parent).Nodup) (hv : state.points o.address.vertex=none) :
    ∀ c, c∈PairedHistory.children o.address.parent o.address.vertex f o.birth →
      readFacet (commit state o f) c.labels=some c.facet := by
  obtain ⟨h0,h1,h2,_⟩ := (readFacet_some _ _ _).mp hf
  have hp0 := keep_point state.points o.address.vertex o.address.parent.1 (birthPoint f o.birth) f.p0 h0 hv
  have hp1 := keep_point state.points o.address.vertex o.address.parent.2.1 (birthPoint f o.birth) f.p1 h1 hv
  have hp2 := keep_point state.points o.address.vertex o.address.parent.2.2 (birthPoint f o.birth) f.p2 h2 hv
  have hnew : putPoint state.points o.address.vertex (birthPoint f o.birth) o.address.vertex=
      some (birthPoint f o.birth) := by simp [putPoint]
  have hnf := readFacet_fresh state o.address.parent f o.address.vertex hf hv
  intro c hc
  simp only [PairedHistory.children,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact (readFacet_some _ _ _).mpr ⟨hp1,hp2,hnew,emitNormals_child0 _ _ _ _ _ ht hnf⟩
  · exact (readFacet_some _ _ _).mpr ⟨hp2,hp0,hnew,emitNormals_child1 _ _ _ _ _ ht hnf⟩
  · exact (readFacet_some _ _ _).mpr ⟨hp0,hp1,hnew,emitNormals_child2 _ _ _ _ _⟩

theorem commit_domain (state : State) (o : Operation) (f : EFacet) (seen : List Nat)
    (hd : PointDomain state seen) : PointDomain (commit state o f) (seen++[o.address.vertex]) := by
  intro q
  by_cases hq : q=o.address.vertex
  · simp [commit,putPoint,hq]
  · simp [commit,putPoint,hq,hd q]

theorem step_domain (state next : State) (o : Operation) (seen : List Nat)
    (h : KeyedInterpreter.step state o=some next) (hd : PointDomain state seen) :
    PointDomain next (seen++[o.address.vertex]) := by
  unfold KeyedInterpreter.step at h
  obtain ⟨p0,h0,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p1,h1,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p2,h2,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  exact commit_domain state o ⟨p0,p1,p2,n⟩ seen hd

/-- The selected current facet and the independently looked-up keyed facet
are the identical Expr payload. All retained and newly emitted associations
are then preserved by the actual keyed updates. -/
theorem step_refines (state : State) (cs out : List Cell) (o : Operation)
    (hf : Frame state cs) (hs : Simple cs) (hu : Distinct cs)
    (hv : state.points o.address.vertex=none) (ho : PairedHistory.step cs o=some out) :
    ∃ next, KeyedInterpreter.step state o=some next ∧ Frame next out ∧ Simple out ∧ Distinct out := by
  unfold PairedHistory.step at ho
  obtain ⟨c,hget,ho⟩ := Option.bind_eq_some_iff.mp ho
  split at ho
  next he =>
    cases Option.some.inj ho
    let f := rotate o.address.turn c.facet
    have hread : readFacet state o.address.parent=some f := by
      rw [←he]
      exact readFacet_rotates state c.labels c.facet o.address.turn hf.1 (hf.2 c (List.mem_of_getElem? hget))
    have hparent := parent_simple cs o c hget he hs
    have hfresh := frame_fresh state cs o.address.vertex hf hv
    have htop := replacement_properties cs o c hget he hs hu hfresh
    refine ⟨commit state o f,step_of_readFacet state o f hread,⟨commit_extensional state o f hf.1,?_⟩,
      htop.1,htop.2⟩
    intro d hd
    simp only [List.mem_append] at hd
    rcases hd with (hl | hm) | hr
    · exact committed_retained state o f d.facet d.labels (hf.2 d (List.mem_of_mem_take hl)) hv
        (retained_not_parent cs o c hget he hu d (Or.inl hl))
    · exact committed_children state o f hread hparent hv d hm
    · exact committed_retained state o f d.facet d.labels (hf.2 d (List.mem_of_mem_drop hr)) hv
        (retained_not_parent cs o c hget he hu d (Or.inr hr))
  next he => contradiction

end ConvexUnfolding.SectionC.LookupAssociation
