module

public import ConvexUnfolding.Polyhedron.LiteralStellarBirth
public import ConvexUnfolding.Polyhedron.AnnotatedFiniteFamily

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Complete literal arithmetic history, with derived annotation existence and
common finite coordinate error bounds for its actual outputs. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.LiteralStellarHistory
open Lean.Grind
open ConvexUnfolding.SectionC.DividedDifference
open ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.AnalyticCircuit
open ConvexUnfolding.SectionC.AnnotatedFiniteFamily
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.StellarHistoryJet (Birth Step)
open ConvexUnfolding.SectionB.StellarBirthJet (Stationary)

/-- Actual three-child replacement, using the same computed parent area and apex. -/
def split (f : EFacet) (b : Birth) : List EFacet :=
  let v := birthPoint f b
  [⟨f.p1,f.p2,v,(side0 f b).normal⟩,
   ⟨f.p2,f.p0,v,(side1 f b).normal⟩,
   ⟨f.p0,f.p1,v,(side2 f b).normal⟩]

/-- Exact commutation with the proved first-jet stellar construction. -/
theorem split_jets (f : EFacet) (b : Birth) :
    (split f b).map EFacet.jet=StellarHistoryJet.split f.jet b := by
  unfold split StellarHistoryJet.split StellarHistoryJet.child
  simp only [List.map_cons,List.map_nil,EFacet.jet]
  rw [birthPoint_jet,normal0_jet,normal1_jet,normal2_jet]
  rfl

theorem split_good (f : EFacet) (b : Birth) (hf : f.Good) (hb : b.Valid) :
    ∀ g, g∈split f b → g.Good := by
  have hp := birthPoint_safe f b hf hb
  obtain ⟨hs0,hs1,hs2,hn0,hn1,hn2⟩ := sides_safe f b hf hb
  intro g hg
  have hgj : g.jet∈StellarHistoryJet.split f.jet b := by
    rw [← split_jets]
    exact List.mem_map.mpr ⟨g,hg,rfl⟩
  have hgood := StellarHistoryJet.split_good f.jet b hf.2 hb g.jet hgj
  refine ⟨?_,hgood⟩
  simp only [split,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨hf.1.2.1,hf.1.2.2.1,hp,hn0⟩
  · exact ⟨hf.1.2.2.1,hf.1.1,hp,hn1⟩
  · exact ⟨hf.1.1,hf.1.2.1,hp,hn2⟩

def step (fs : List EFacet) (s : Step) : Option (List EFacet) := do
  let f ← fs[s.facetIndex]?
  return fs.take s.facetIndex ++ split f s.birth ++ fs.drop (s.facetIndex+1)

def history : List EFacet → List Step → Option (List EFacet)
  | fs,[] => some fs
  | fs,s::ss => do history (← step fs s) ss

theorem step_good (fs : List EFacet) (s : Step) (out : List EFacet)
    (hf : ∀ f, f∈fs → f.Good) (hs : s.birth.Valid) (ho : step fs s=some out) :
    ∀ f, f∈out → f.Good := by
  unfold step at ho
  obtain ⟨f,hfget,he⟩ := Option.bind_eq_some_iff.mp ho
  cases Option.some.inj he
  have hfm : f∈fs := List.mem_of_getElem? hfget
  intro g hg
  simp only [List.mem_append] at hg
  rcases hg with (hleft | hmid) | hright
  · exact hf g (List.mem_of_mem_take hleft)
  · exact split_good f s.birth (hf f hfm) hs g hmid
  · exact hf g (List.mem_of_mem_drop hright)

/-- This induction operates on actual rational Exprs, including every emitted
normal. Safety and all first-jet geometric invariants are propagated together. -/
theorem history_good (fs : List EFacet) (ss : List Step) (out : List EFacet)
    (hf : ∀ f, f∈fs → f.Good) (hs : ∀ s, s∈ss → s.birth.Valid)
    (ho : history fs ss=some out) : ∀ f, f∈out → f.Good := by
  induction ss generalizing fs with
  | nil => cases Option.some.inj ho; exact hf
  | cons s ss ih =>
    unfold history at ho
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp ho
    apply ih mid (step_good fs s mid hf (hs s (by simp)) hm)
    · intro t ht
      exact hs t (by simp [ht])
    · exact ho

/-- The actual literal interpreter commutes with the full first-jet history. -/
theorem step_jets (fs : List EFacet) (s : Step) (out : List EFacet)
    (ho : step fs s=some out) :
    StellarHistoryJet.step (fs.map EFacet.jet) s=some (out.map EFacet.jet) := by
  unfold step at ho
  obtain ⟨f,hfget,he⟩ := Option.bind_eq_some_iff.mp ho
  cases Option.some.inj he
  unfold StellarHistoryJet.step
  simp only [List.getElem?_map,hfget,Option.map_some,Option.bind_some]
  rw [List.map_append,List.map_append,List.map_take,List.map_drop,split_jets]
  rfl

theorem history_jets (fs : List EFacet) (ss : List Step) (out : List EFacet)
    (ho : history fs ss=some out) :
    StellarHistoryJet.history (fs.map EFacet.jet) ss=some (out.map EFacet.jet) := by
  induction ss generalizing fs with
  | nil => cases Option.some.inj ho; rfl
  | cons s ss ih =>
    unfold history at ho
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp ho
    have hmid := step_jets fs s mid hm
    have hout := ih mid ho
    simp [StellarHistoryJet.history,hmid,hout]

def coordinateRecord (e : Expr) : Coordinate := ⟨e,(totalJet e).value⟩

def pointCoordinates (p : E3) : List Coordinate :=
  [coordinateRecord p.x,coordinateRecord p.y,coordinateRecord p.z]

def coordinates (fs : List EFacet) : List Coordinate :=
  fs.flatMap fun f => pointCoordinates f.p0++pointCoordinates f.p1++pointCoordinates f.p2

def CorrectCoordinate (c : Coordinate) : Prop :=
  Safe c.circuit ∧ (totalJet c.circuit).value=c.reference ∧ (totalJet c.circuit).slope=0

theorem pointCoordinates_correct (p : E3) (hp : p.Safe) (hs : Stationary p.jet) :
    ∀ c, c∈pointCoordinates p → CorrectCoordinate c := by
  intro c hc
  simp only [pointCoordinates,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨hp.1,rfl,hs.1⟩
  · exact ⟨hp.2.1,rfl,hs.2.1⟩
  · exact ⟨hp.2.2,rfl,hs.2.2⟩

theorem coordinates_correct (fs : List EFacet) (hf : ∀ f, f∈fs → f.Good) :
    ∀ c, c∈coordinates fs → CorrectCoordinate c := by
  intro c hc
  obtain ⟨f,hfmem,hc⟩ := List.mem_flatMap.mp hc
  have hfg := hf f hfmem
  simp only [List.mem_append] at hc
  rcases hc with (h0 | h1) | h2
  · exact pointCoordinates_correct f.p0 hfg.1.1 hfg.2.1 c h0
  · exact pointCoordinates_correct f.p1 hfg.1.2.1 hfg.2.2.1 c h1
  · exact pointCoordinates_correct f.p2 hfg.1.2.2.1 hfg.2.2.2.1 c h2

theorem coordinate_check_complete (c : Coordinate) (hc : CorrectCoordinate c) :
    ∃ a, checkCoordinate c=some a := by
  obtain ⟨a,ha,hj⟩ := safe_annotation c.circuit hc.1
  have hcond : a.jet.value=c.reference ∧ a.jet.slope=0 := by rw [hj]; exact hc.2
  exact ⟨a,by simp [checkCoordinate,ha,hcond]⟩

theorem coordinates_check_complete (cs : List Coordinate)
    (hc : ∀ c, c∈cs → CorrectCoordinate c) : ∃ out, checkCoordinates cs=some out := by
  induction cs with
  | nil => exact ⟨_,rfl⟩
  | cons c cs ih =>
    obtain ⟨a,ha⟩ := coordinate_check_complete c (hc c (by simp))
    obtain ⟨out,ho⟩ := ih (by intro d hd; exact hc d (by simp [hd]))
    exact ⟨⟨a::out.annotations,max a.domain out.domain,max (secondExponent a) out.error⟩,
      by simp [checkCoordinates,ha,ho]⟩

/-- The ACTUAL circuit history computes finite common A0,A certificates;
existence is proved from its geometry, not demanded from a runtime oracle. -/
theorem history_coordinate_certificate (fs : List EFacet) (ss : List Step) (out : List EFacet)
    (hf : ∀ f, f∈fs → f.Good) (hs : ∀ s, s∈ss → s.birth.Valid)
    (ho : history fs ss=some out) :
    ∃ cert, checkCoordinates (coordinates out)=some cert ∧
      ∀ u, InDomain cert.domain u → ∀ c, c∈coordinates out →
        ∃ v, c.circuit.eval u=some v ∧ Bounded (v-c.reference) (power cert.error*u*u) := by
  have hg := history_good fs ss out hf hs ho
  obtain ⟨cert,hcert⟩ := coordinates_check_complete (coordinates out) (coordinates_correct out hg)
  exact ⟨cert,hcert,fun u hu => checked_coordinates_sound _ cert hcert u hu⟩

end ConvexUnfolding.SectionC.LiteralStellarHistory
