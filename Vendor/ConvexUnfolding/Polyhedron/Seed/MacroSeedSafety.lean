module

public import ConvexUnfolding.Polyhedron.Seed.MacroDependencySafety
public import ConvexUnfolding.Polyhedron.PointwiseSpatialArea

/-!
# Actual macro output safety and backward stellar normal regularity

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

The fixed face/register association covers every macro point and normal.
Defined final literal history outputs force every seed expression and vertical
normal denominator to be defined and nonzero, including removed parent faces.
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroSeedSafety

open CircuitProgram MacroCircuitLift MacroDependencyLayout PointwiseEvaluation
  DividedDifference ExprSafety LiteralStellarBirth LiteralStellarHistory
  LiteralBodyCertificate PointwiseStellarValues PointwiseStellarHistory
  PointwiseSpatialArea AnalyticCircuit
open StellarHistoryJet (Birth Step)

def tripleRegisters (r : Nat×Nat×Nat) : List Nat := [r.1,r.2.1,r.2.2]

/-- Every literal coordinate and normal register supplied by the fixed macro. -/
def outputRegisters : List Nat :=
  MacroCircuitData.pointRegisters.flatMap tripleRegisters ++
    MacroCircuitData.normalRegisters.flatMap tripleRegisters

theorem macro_point_coverage :
    ∀i : Fin MacroCircuitData.pointRegisters.length,
      ∃j : Fin MacroCircuitData.faces.length,
        i.val=(MacroCircuitData.faces[j]).1 ∨
        i.val=(MacroCircuitData.faces[j]).2.1 ∨
        i.val=(MacroCircuitData.faces[j]).2.2 := by decide +kernel

theorem macro_normal_count :
    MacroCircuitData.normalRegisters.length=MacroCircuitData.faces.length := by decide +kernel

theorem zip_member_of_get {α : Type u} {β : Type v} (xs : List α) (ys : List β)
    (i : Nat) (a : α) (b : β) (hx : xs[i]?=some a) (hy : ys[i]?=some b) :
    (a,b)∈xs.zip ys := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons x xs ih =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases i with
      | zero =>
        have ha : x=a := by simpa using hx
        have hb : y=b := by simpa using hy
        simp [ha,hb]
      | succ i =>
        have hm := ih ys i (by simpa using hx) (by simpa using hy)
        simp only [List.zip_cons_cons,List.mem_cons]
        exact Or.inr hm

/-- Actual finite face and normal lookups give membership in the actual
expression facet list, without a proposed numerical trace. -/
theorem macro_facet_member (env : List Node) (j : Nat) (f n : Nat×Nat×Nat)
    (hf : MacroCircuitData.faces[j]?=some f)
    (hn : MacroCircuitData.normalRegisters[j]?=some n) :
    (EFacet.mk ((points env)[f.1]?.getD zeroPoint)
      ((points env)[f.2.1]?.getD zeroPoint) ((points env)[f.2.2]?.getD zeroPoint)
      (expression3 env n))∈facets env := by
  apply List.mem_map.mpr
  refine ⟨(f,expression3 env n),?_,rfl⟩
  apply zip_member_of_get MacroCircuitData.faces (normals env) j f (expression3 env n) hf
  simp only [MacroCircuitLift.normals,List.getElem?_map,hn,Option.map_some]

theorem macro_points_defined (u : Rat) (env : List Node)
    (hd : ∀f, f∈facets env → f.DefinedAt u) :
    ∀ids, ids∈MacroCircuitData.pointRegisters → (expression3 env ids).DefinedAt u := by
  intro ids hids
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hids
  obtain ⟨j,hcover⟩ := macro_point_coverage ⟨i,hi⟩
  have hjn : j.val<MacroCircuitData.normalRegisters.length := by
    rw [macro_normal_count]
    exact j.isLt
  let f := MacroCircuitData.faces[j]
  let n := MacroCircuitData.normalRegisters[j.val]
  have hfm := macro_facet_member env j.val f n
    (List.getElem?_eq_getElem j.isLt) (List.getElem?_eq_getElem hjn)
  have hf := hd _ hfm
  have hpoint : ((points env)[i]?.getD zeroPoint)=expression3 env ids := by
    simp only [points,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,
      Option.getD_some,he]
  have hlookup : ((points env)[i]?.getD zeroPoint).DefinedAt u := by
    rcases hcover with h | h | h
    · change i=f.1 at h
      rw [h]
      exact hf.1
    · change i=f.2.1 at h
      rw [h]
      exact hf.2.1
    · change i=f.2.2 at h
      rw [h]
      exact hf.2.2.1
  rw [hpoint] at hlookup
  exact hlookup

theorem macro_normals_defined (u : Rat) (env : List Node)
    (hd : ∀f, f∈facets env → f.DefinedAt u) :
    ∀ids, ids∈MacroCircuitData.normalRegisters → (expression3 env ids).DefinedAt u := by
  intro ids hids
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hids
  have hif : i<MacroCircuitData.faces.length := by rw [←macro_normal_count]; exact hi
  have hids' : MacroCircuitData.normalRegisters[i]?=some ids := by
    rw [List.getElem?_eq_getElem hi,he]
  have hh := hd _ (macro_facet_member env i (MacroCircuitData.faces[i]) ids
    (List.getElem?_eq_getElem hif) hids')
  exact hh.2.2.2

/-- All output-register expression safety follows from the fixed actual
facet association; it is not a separate required register-safety premise. -/
theorem macro_roots_defined (u : Rat) (env : List Node)
    (hd : ∀f, f∈facets env → f.DefinedAt u) : KnownDefined u env outputRegisters := by
  intro i hi
  rcases List.mem_append.mp hi with hp | hn
  · obtain ⟨ids,hids,hi⟩ := List.mem_flatMap.mp hp
    have hh := macro_points_defined u env hd ids hids
    simp only [tripleRegisters,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2
  · obtain ⟨ids,hids,hi⟩ := List.mem_flatMap.mp hn
    have hh := macro_normals_defined u env hd ids hids
    simp only [tripleRegisters,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2

/-- The actual child apex AST contains the parent's area division; definedness
therefore forces the removed parent's vertical normal to be nonzero. -/
theorem birthPoint_parent_normal_nonzero (u : Rat) (f : EFacet) (b : Birth)
    (h : (birthPoint f b).DefinedAt u) : value u f.normal.z≠0 := by
  have ha := apex_defined u f.p0 f.p1 f.p2 (side0 f b).slope (side1 f b).slope
    (side2 f b).slope b.relief h
  have hs : DefinedAt u (side0 f b).slope := ha.2.2.2.1
  have harea : DefinedAt u (area f) := hs.1.2
  exact harea.2.2

theorem split_parent_normal_nonzero (u : Rat) (f : EFacet) (b : Birth)
    (hd : ∀g, g∈split f b → g.DefinedAt u) : value u f.normal.z≠0 := by
  have hh := hd ⟨f.p1,f.p2,birthPoint f b,(side0 f b).normal⟩ (by simp [split])
  exact birthPoint_parent_normal_nonzero u f b hh.2.2.1

theorem step_normal_nonzero_parent (u : Rat) (fs : List EFacet) (s : Step) (out : List EFacet)
    (ho : step fs s=some out) (hd : ∀f, f∈out → f.DefinedAt u)
    (hn : ∀f, f∈out → value u f.normal.z≠0) :
    ∀f, f∈fs → value u f.normal.z≠0 := by
  unfold step at ho
  obtain ⟨f,hget,he⟩ := Option.bind_eq_some_iff.mp ho
  cases Option.some.inj he
  have hparent : value u f.normal.z≠0 := split_parent_normal_nonzero u f s.birth
    (fun g hg => hd g (by simp [hg]))
  obtain ⟨hi,hif⟩ := List.getElem?_eq_some_iff.mp hget
  have heq : fs.take s.facetIndex ++ f::fs.drop (s.facetIndex+1)=fs := by
    rw [←hif,List.getElem_cons_drop hi,List.take_append_drop]
  intro g hg
  rw [←heq] at hg
  simp only [List.mem_append,List.mem_cons] at hg
  rcases hg with hleft | hsame | hright
  · exact hn g (by simp [hleft])
  · cases hsame; exact hparent
  · exact hn g (by simp [hright])

/-- Backward ordinary vertical-normal regularity for the actual partial
history, including every removed seed face and every retained seed face. -/
theorem history_normal_nonzero_parent (u : Rat) (fs : List EFacet) (ss : List Step)
    (out : List EFacet) (ho : history fs ss=some out)
    (hd : ∀f, f∈out → f.DefinedAt u)
    (hn : ∀f, f∈out → value u f.normal.z≠0) :
    ∀f, f∈fs → value u f.normal.z≠0 := by
  induction ss generalizing fs with
  | nil => cases Option.some.inj ho; exact hn
  | cons s ss ih =>
    unfold history at ho
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp ho
    have hmid := history_defined_parent u mid ss out ho hd
    exact step_normal_nonzero_parent u fs s mid hm hmid (ih mid ho)

theorem checked_normal_nonzero (fs : List EFacet) (cert : Certificate)
    (hc : checkBody fs=some cert) (u : Rat) (hu : InDomain cert.domain u) :
    ∀f, f∈fs → value u f.normal.z≠0 := by
  have hb := checkBody_sound fs cert hc u hu
  intro f hf
  obtain ⟨v,hv,hn⟩ := hb.2.2 ⟨f.normal.z,false⟩
    (List.mem_flatMap.mpr ⟨f,hf,by simp⟩)
  change f.normal.z.eval u=some v at hv
  change v≠0 at hn
  rw [(eval_defined u f.normal.z v hv).2]
  exact hn

/-- A literal final certificate alone derives the seed safety and nonzero
vertical normals needed by the ordinary-parameter seed geometry. -/
theorem checked_history_seed_safety (fs : List EFacet) (ss : List Step) (out : List EFacet)
    (cert : Certificate) (ho : history fs ss=some out) (hc : checkBody out=some cert)
    (u : Rat) (hu : InDomain cert.domain u) :
    (∀f, f∈fs → f.DefinedAt u) ∧ (∀f, f∈fs → value u f.normal.z≠0) := by
  have hd := body_defined out cert hc u hu
  have hn := checked_normal_nonzero out cert hc u hu
  exact ⟨history_defined_parent u fs ss out ho hd,
    history_normal_nonzero_parent u fs ss out ho hd hn⟩

/-- Convenient macro endpoint for composing checked register ancestry with
the actual completed stellar history and its analytic domain. -/
theorem checked_macro_roots (env : List Node) (ss : List Step) (out : List EFacet)
    (cert : Certificate) (ho : history (facets env) ss=some out) (hc : checkBody out=some cert)
    (u : Rat) (hu : InDomain cert.domain u) :
    KnownDefined u env outputRegisters ∧
      (∀f, f∈facets env → value u f.normal.z≠0) := by
  have hs := checked_history_seed_safety (facets env) ss out cert ho hc u hu
  exact ⟨macro_roots_defined u env hs.1,hs.2⟩

end ConvexUnfolding.SectionC.MacroSeedSafety
