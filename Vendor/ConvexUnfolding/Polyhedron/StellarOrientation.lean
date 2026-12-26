module

public import ConvexUnfolding.Polyhedron.LiteralStellarHistory

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Positive barycentric births preserve the reference physical area sign. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.StellarOrientation
open Lean.Grind
open ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.LiteralStellarHistory
open ConvexUnfolding.SectionC.StellarHistoryJet (Birth Step)

def PositiveBirth (b : Birth) : Prop := 0<b.b0 ∧ 0<b.b1 ∧ 0<b.b2 ∧ b.b0+b.b1+b.b2=1

theorem positive_valid (b : Birth) (h : PositiveBirth b) : b.Valid := by
  unfold PositiveBirth Birth.Valid at *
  grind

theorem positive_cycle (b : Birth) (h : PositiveBirth b) : PositiveBirth b.cycle := by
  unfold PositiveBirth Birth.cycle at *
  grind

def Oriented (f : EFacet) : Prop := f.Good ∧ 0<(totalJet (area f)).value

theorem child_area (f : StellarHistoryJet.Facet) (b : Birth)
    (v : ConvexUnfolding.SectionB.StellarBirthJet.J3)
    (hf : StellarHistoryJet.Good f) (hb : b.Valid)
    (hv : StellarHistoryJet.BirthReference f b v) :
    (StellarHistoryJet.area (StellarHistoryJet.child f b v)).value=
      b.b0*(StellarHistoryJet.area f).value := by
  have hnz := (StellarHistoryJet.side_normal f b hf hb).2.2.1
  rw [StellarHistoryJet.area_value,StellarHistoryJet.area_value,StellarHistoryJet.child_det f b v hb hv]
  change b.b0*f.det/(StellarHistoryJet.sideNormal f b).z.value=b.b0*(f.det/f.normal.z.value)
  rw [hnz]
  grind

theorem jet_split_positive (f : StellarHistoryJet.Facet) (b : Birth)
    (hf : StellarHistoryJet.Good f) (ha : 0<(StellarHistoryJet.area f).value)
    (hb : PositiveBirth b) :
    ∀ g, g∈StellarHistoryJet.split f b → 0<(StellarHistoryJet.area g).value := by
  have hvalid := positive_valid b hb
  have hv := StellarHistoryJet.birth_reference f b hf hvalid
  have hf1 := StellarHistoryJet.cycle_good f hf
  have hf2 := StellarHistoryJet.cycle_good f.cycle hf1
  have hb1 := positive_cycle b hb
  have hb2 := positive_cycle b.cycle hb1
  have hv1 := StellarHistoryJet.reference_cycle f b _ hv
  have hv2 := StellarHistoryJet.reference_cycle f.cycle b.cycle _ hv1
  intro g hg
  simp only [StellarHistoryJet.split,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl
  · rw [child_area f b _ hf hvalid hv]
    exact Rat.mul_pos hb.1 ha
  · rw [child_area f.cycle b.cycle _ hf1 (positive_valid _ hb1) hv1,StellarHistoryJet.area_cycle]
    exact Rat.mul_pos hb1.1 ha
  · rw [child_area f.cycle.cycle b.cycle.cycle _ hf2 (positive_valid _ hb2) hv2,
      StellarHistoryJet.area_cycle,StellarHistoryJet.area_cycle]
    exact Rat.mul_pos hb2.1 ha

theorem split_oriented (f : EFacet) (b : Birth) (hf : Oriented f) (hb : PositiveBirth b) :
    ∀ g, g∈LiteralStellarHistory.split f b → Oriented g := by
  intro g hg
  refine ⟨LiteralStellarHistory.split_good f b hf.1 (positive_valid b hb) g hg,?_⟩
  rw [area_jet]
  have hgj : g.jet∈StellarHistoryJet.split f.jet b := by
    rw [← split_jets]
    exact List.mem_map.mpr ⟨g,hg,rfl⟩
  exact jet_split_positive f.jet b hf.1.2 (by simpa only [area_jet] using hf.2) hb g.jet hgj

theorem step_oriented (fs : List EFacet) (s : Step) (out : List EFacet)
    (hf : ∀ f, f∈fs → Oriented f) (hs : PositiveBirth s.birth)
    (ho : LiteralStellarHistory.step fs s=some out) : ∀ f, f∈out → Oriented f := by
  unfold LiteralStellarHistory.step at ho
  obtain ⟨f,hfget,he⟩ := Option.bind_eq_some_iff.mp ho
  cases Option.some.inj he
  have hfm : f∈fs := List.mem_of_getElem? hfget
  intro g hg
  simp only [List.mem_append] at hg
  rcases hg with (hleft | hmid) | hright
  · exact hf g (List.mem_of_mem_take hleft)
  · exact split_oriented f s.birth (hf f hfm) hs g hmid
  · exact hf g (List.mem_of_mem_drop hright)

theorem history_oriented (fs : List EFacet) (ss : List Step) (out : List EFacet)
    (hf : ∀ f, f∈fs → Oriented f) (hs : ∀ s, s∈ss → PositiveBirth s.birth)
    (ho : LiteralStellarHistory.history fs ss=some out) : ∀ f, f∈out → Oriented f := by
  induction ss generalizing fs with
  | nil => cases Option.some.inj ho; exact hf
  | cons s ss ih =>
    unfold LiteralStellarHistory.history at ho
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp ho
    apply ih mid (step_oriented fs s mid hf (hs s (by simp)) hm)
    · intro t ht
      exact hs t (by simp [ht])
    · exact ho

end ConvexUnfolding.SectionC.StellarOrientation
