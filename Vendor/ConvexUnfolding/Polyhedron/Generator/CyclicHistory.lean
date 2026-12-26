module

public import ConvexUnfolding.Polyhedron.Seed.MacroSeedSafety
public import ConvexUnfolding.Polyhedron.StellarHistoryTotal

/-!
# Literal stellar histories with explicit cyclic parent order

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

The Python guard builder obtains a normal by an unordered face key, then uses
the ordered parent triple in its descriptor. A cyclic turn is therefore an
explicit operation before the existing literal split. No arithmetic expression
is identified with a reassociation or a permutation of its operands.
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.CyclicHistory

open LiteralStellarBirth LiteralStellarHistory StellarOrientation
  PointwiseEvaluation PointwiseStellarValues PointwiseStellarHistory
  LiteralBodyCertificate PointwiseSpatialArea AnalyticCircuit
open StellarHistoryJet (Birth)

inductive Turn where
  | stay | once | twice
  deriving DecidableEq, BEq, Repr

def cycle (f : EFacet) : EFacet := ⟨f.p1,f.p2,f.p0,f.normal⟩

def rotate : Turn → EFacet → EFacet
  | .stay,f => f
  | .once,f => cycle f
  | .twice,f => cycle (cycle f)

@[simp] theorem rotate_normal (r : Turn) (f : EFacet) :
    (rotate r f).normal=f.normal := by cases r <;> rfl

theorem cycle_oriented (f : EFacet) (hf : Oriented f) : Oriented (cycle f) := by
  refine ⟨⟨?_,StellarHistoryJet.cycle_good f.jet hf.1.2⟩,?_⟩
  · exact ⟨hf.1.1.2.1,hf.1.1.2.2.1,hf.1.1.1,hf.1.1.2.2.2⟩
  · rw [area_jet]
    change 0<(StellarHistoryJet.area f.jet.cycle).value
    rw [StellarHistoryJet.area_cycle]
    exact hf.2

theorem rotate_oriented (r : Turn) (f : EFacet) (hf : Oriented f) :
    Oriented (rotate r f) := by
  cases r with
  | stay => exact hf
  | once => exact cycle_oriented f hf
  | twice => exact cycle_oriented (cycle f) (cycle_oriented f hf)

theorem rotate_defined_iff (r : Turn) (f : EFacet) (u : Rat) :
    (rotate r f).DefinedAt u ↔ f.DefinedAt u := by
  cases r <;> simp only [rotate,cycle,EFacet.DefinedAt] <;> grind only

theorem rotate_pointwise (r : Turn) (f : EFacet) (s : Rat)
    (hf : PointwiseStellarAlgebra.Good s (f.value (s*s))) :
    PointwiseStellarAlgebra.Good s ((rotate r f).value (s*s)) := by
  cases r with
  | stay => exact hf
  | once => exact PointwiseStellarAlgebra.cycle_good s (f.value (s*s)) hf
  | twice =>
    exact PointwiseStellarAlgebra.cycle_good s _
      (PointwiseStellarAlgebra.cycle_good s (f.value (s*s)) hf)

structure Action where
  facetIndex : Nat
  turn : Turn
  birth : Birth
  deriving Repr

def step (fs : List EFacet) (s : Action) : Option (List EFacet) := do
  let f ← fs[s.facetIndex]?
  return fs.take s.facetIndex ++ split (rotate s.turn f) s.birth ++
    fs.drop (s.facetIndex+1)

def history : List EFacet → List Action → Option (List EFacet)
  | fs,[] => some fs
  | fs,s::ss => do history (← step fs s) ss

def indicesAccepted : Nat → List Action → Bool
  | _,[] => true
  | n,s::ss => decide (s.facetIndex<n) && indicesAccepted (n+2) ss

theorem step_exists (fs : List EFacet) (s : Action) (hi : s.facetIndex<fs.length) :
    ∃ out, step fs s=some out ∧ out.length=fs.length+2 := by
  let f := fs[s.facetIndex]
  have hget : fs[s.facetIndex]?=some f := List.getElem?_eq_getElem hi
  let out := fs.take s.facetIndex++split (rotate s.turn f) s.birth++fs.drop (s.facetIndex+1)
  refine ⟨out,?_,?_⟩
  · simp [step,hget,out]
  · simp only [out,List.length_append,List.length_take,List.length_drop,split,
      List.length_cons,List.length_nil]
    omega

theorem history_exists (fs : List EFacet) (ss : List Action)
    (hi : indicesAccepted fs.length ss=true) :
    ∃ out, history fs ss=some out ∧ out.length=fs.length+2*ss.length := by
  induction ss generalizing fs with
  | nil => exact ⟨fs,rfl,by simp⟩
  | cons s ss ih =>
    simp only [indicesAccepted,Bool.and_eq_true,decide_eq_true_eq] at hi
    obtain ⟨mid,hm,hlen⟩ := step_exists fs s hi.1
    have hit : indicesAccepted mid.length ss=true := by rw [hlen]; exact hi.2
    obtain ⟨out,ho,holen⟩ := ih mid hit
    refine ⟨out,by simp [history,hm,ho],?_⟩
    simp only [List.length_cons]
    omega

theorem step_forward (P : EFacet → Prop)
    (hr : ∀ r f, P f → P (rotate r f))
    (hs : ∀ f b, PositiveBirth b → P f → ∀ g, g∈split f b → P g)
    (fs : List EFacet) (s : Action) (out : List EFacet)
    (hf : ∀ f, f∈fs → P f) (hb : PositiveBirth s.birth)
    (ho : step fs s=some out) : ∀ f, f∈out → P f := by
  unfold step at ho
  obtain ⟨f,hget,he⟩ := Option.bind_eq_some_iff.mp ho
  cases Option.some.inj he
  intro g hg
  simp only [List.mem_append] at hg
  rcases hg with (hleft | hmid) | hright
  · exact hf g (List.mem_of_mem_take hleft)
  · exact hs _ _ hb (hr s.turn f (hf f (List.mem_of_getElem? hget))) g hmid
  · exact hf g (List.mem_of_mem_drop hright)

theorem history_oriented (fs : List EFacet) (ss : List Action) (out : List EFacet)
    (hf : ∀ f, f∈fs → Oriented f) (hs : ∀ s, s∈ss → PositiveBirth s.birth)
    (ho : history fs ss=some out) : ∀ f, f∈out → Oriented f := by
  induction ss generalizing fs with
  | nil => cases Option.some.inj ho; exact hf
  | cons s ss ih =>
    unfold history at ho
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp ho
    apply ih mid (step_forward Oriented rotate_oriented
      (fun f b hb hf => split_oriented f b hf hb) fs s mid hf (hs s (by simp)) hm)
    · intro t ht; exact hs t (by simp [ht])
    · exact ho

theorem step_backward (P : EFacet → Prop)
    (hr : ∀ r f, P (rotate r f) → P f)
    (hs : ∀ f b, (∀ g, g∈split f b → P g) → P f)
    (fs : List EFacet) (s : Action) (out : List EFacet)
    (ho : step fs s=some out) (hout : ∀ f, f∈out → P f) :
    ∀ f, f∈fs → P f := by
  unfold step at ho
  obtain ⟨f,hget,he⟩ := Option.bind_eq_some_iff.mp ho
  cases Option.some.inj he
  have hp : P f := hr s.turn f (hs (rotate s.turn f) s.birth (fun g hg => hout g (by simp [hg])))
  obtain ⟨hi,hif⟩ := List.getElem?_eq_some_iff.mp hget
  have heq : fs.take s.facetIndex ++ f::fs.drop (s.facetIndex+1)=fs := by
    rw [←hif,List.getElem_cons_drop hi,List.take_append_drop]
  intro g hg
  rw [←heq] at hg
  simp only [List.mem_append,List.mem_cons] at hg
  rcases hg with hleft | hsame | hright
  · exact hout g (by simp [hleft])
  · cases hsame; exact hp
  · exact hout g (by simp [hright])

theorem history_backward (P : EFacet → Prop)
    (hr : ∀ r f, P (rotate r f) → P f)
    (hs : ∀ f b, (∀ g, g∈split f b → P g) → P f)
    (fs : List EFacet) (ss : List Action) (out : List EFacet)
    (ho : history fs ss=some out) (hout : ∀ f, f∈out → P f) :
    ∀ f, f∈fs → P f := by
  induction ss generalizing fs with
  | nil => cases Option.some.inj ho; exact hout
  | cons s ss ih =>
    unfold history at ho
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp ho
    exact step_backward P hr hs fs s mid hm (ih mid ho)

theorem history_defined_parent (u : Rat) (fs : List EFacet) (ss : List Action)
    (out : List EFacet) (ho : history fs ss=some out)
    (hd : ∀ f, f∈out → f.DefinedAt u) : ∀ f, f∈fs → f.DefinedAt u :=
  history_backward (fun f => f.DefinedAt u)
    (fun r f h => (rotate_defined_iff r f u).mp h)
    (PointwiseStellarHistory.split_defined_parent u) fs ss out ho hd

theorem checked_seed_safety (fs : List EFacet) (ss : List Action) (out : List EFacet)
    (cert : Certificate) (ho : history fs ss=some out) (hc : checkBody out=some cert)
    (u : Rat) (hu : InDomain cert.domain u) :
    (∀ f, f∈fs → f.DefinedAt u) ∧ (∀ f, f∈fs → value u f.normal.z≠0) := by
  have hd := body_defined out cert hc u hu
  have hn := MacroSeedSafety.checked_normal_nonzero out cert hc u hu
  have hh := history_backward (fun f => f.DefinedAt u ∧ value u f.normal.z≠0)
    (fun r f h => ⟨(rotate_defined_iff r f u).mp h.1,by simpa using h.2⟩)
    (fun f b h => ⟨PointwiseStellarHistory.split_defined_parent u f b (fun g hg => (h g hg).1),
      MacroSeedSafety.split_parent_normal_nonzero u f b (fun g hg => (h g hg).1)⟩)
    fs ss out ho (fun f hf => ⟨hd f hf,hn f hf⟩)
  exact ⟨fun f hf => (hh f hf).1,fun f hf => (hh f hf).2⟩

theorem step_pointwise (squeeze : Rat) (fs : List EFacet) (st : Action) (out : List EFacet)
    (hf : ∀ f, f∈fs → PointwiseStellarAlgebra.Good squeeze (f.value (squeeze*squeeze)))
    (ho : step fs st=some out) (hout : ∀ f, f∈out → f.DefinedAt (squeeze*squeeze)) :
    ∀ f, f∈out → PointwiseStellarAlgebra.Good squeeze (f.value (squeeze*squeeze)) := by
  unfold step at ho
  obtain ⟨f,hget,he⟩ := Option.bind_eq_some_iff.mp ho
  cases Option.some.inj he
  let g := rotate st.turn f
  have hchild := hout ⟨g.p1,g.p2,birthPoint g st.birth,(side0 g st.birth).normal⟩
    (by simp [g,split])
  have hparent := rotate_pointwise st.turn f squeeze (hf f (List.mem_of_getElem? hget))
  have hnew := PointwiseStellarBirth.split_pointwise squeeze g st.birth hparent hchild.2.2.1
  intro q hq
  simp only [List.mem_append] at hq
  rcases hq with (hleft | hmid) | hright
  · exact hf q (List.mem_of_mem_take hleft)
  · exact hnew q hmid
  · exact hf q (List.mem_of_mem_drop hright)

theorem history_pointwise (s : Rat) (fs : List EFacet) (ss : List Action) (out : List EFacet)
    (hf : ∀ f, f∈fs → PointwiseStellarAlgebra.Good s (f.value (s*s)))
    (ho : history fs ss=some out) (hout : ∀ f, f∈out → f.DefinedAt (s*s)) :
    ∀ f, f∈out → PointwiseStellarAlgebra.Good s (f.value (s*s)) := by
  induction ss generalizing fs with
  | nil => cases Option.some.inj ho; exact hf
  | cons st ss ih =>
    unfold history at ho
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp ho
    have hmid := history_defined_parent (s*s) mid ss out ho hout
    exact ih mid (step_pointwise s fs st mid hf hm hmid) ho

theorem history_certificate (fs : List EFacet) (ss : List Action) (out : List EFacet)
    (hf : ∀ f, f∈fs → Oriented f) (hs : ∀ st, st∈ss → PositiveBirth st.birth)
    (ho : history fs ss=some out) :
    ∃ cert, checkBody out=some cert ∧ SemanticBounds out cert := by
  obtain ⟨cert,hc⟩ := checkBody_complete out (history_oriented fs ss out hf hs ho)
  exact ⟨cert,hc,checkBody_sound out cert hc⟩

end ConvexUnfolding.SectionC.CyclicHistory
