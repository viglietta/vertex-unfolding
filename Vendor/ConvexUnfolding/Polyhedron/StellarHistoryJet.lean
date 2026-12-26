module

public import ConvexUnfolding.Polyhedron.StellarNormalJet

/-!
# Complete stellar-history induction for the actual point and normal jets

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The state consists of actual oriented triangular facets. Each operation
removes one current facet and inserts exactly the three literal stellar
children, using that operation's independent rational relief.
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.StellarHistoryJet
open Lean.Grind
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open ConvexUnfolding.SectionB.StellarFirstJet
open ConvexUnfolding.SectionB.StellarBirthJet
open ConvexUnfolding.SectionC.StellarNormalJet

structure Facet where
  p0 : J3
  p1 : J3
  p2 : J3
  normal : J3
  deriving Repr

def Facet.det (f : Facet) : Rat :=
  (projectedArea (difference f.p1 f.p0) (difference f.p2 f.p0)).value

def Good (f : Facet) : Prop :=
  Stationary f.p0 ∧ Stationary f.p1 ∧ Stationary f.p2 ∧
  NormalForm f.normal ∧ f.det≠0 ∧
  (incidence (difference f.p1 f.p0) f.normal).value=0 ∧
  (incidence (difference f.p2 f.p0) f.normal).value=0

def Facet.cycle (f : Facet) : Facet := ⟨f.p1,f.p2,f.p0,f.normal⟩

theorem cycle_det (f : Facet) : f.cycle.det=f.det := by
  unfold Facet.cycle Facet.det projectedArea difference Jet.add Jet.mul Jet.neg
  grind

theorem cycle_good (f : Facet) (h : Good f) : Good f.cycle := by
  rcases h with ⟨h0,h1,h2,hn,hd,hi,hj⟩
  refine ⟨h1,h2,h0,hn,?_,?_,?_⟩
  · rwa [cycle_det]
  · unfold Facet.cycle incidence difference Jet.add Jet.mul Jet.neg at *
    grind
  · unfold Facet.cycle incidence difference Jet.add Jet.mul Jet.neg at *
    grind

theorem incidence_zero_slope (edge normal : J3) (he : Stationary edge)
    (hn : NormalForm normal) (hi : (incidence edge normal).value=0) :
    (incidence edge normal).slope=0 := by
  rcases he with ⟨hx,hy,hz⟩
  rcases hn with ⟨hc,ha,hb,hcz⟩
  unfold incidence Jet.mul Jet.add at *
  rw [hx,hy,hz,ha,hb,hcz]
  grind

theorem unit_jet (normal : J3) (hn : NormalForm normal) :
    (unitEquation normal).value=1 ∧ (unitEquation normal).slope=0 := by
  rcases hn with ⟨hc,ha,hb,hcz⟩
  unfold unitEquation Jet.add Jet.mul Jet.parameter
  rw [hcz]
  unfold gradientSquare at *
  grind

structure Birth where
  b0 : Rat
  b1 : Rat
  b2 : Rat
  relief : Rat
  deriving Repr

def Birth.Valid (b : Birth) : Prop :=
  b.b0≠0 ∧ b.b1≠0 ∧ b.b2≠0 ∧ b.b0+b.b1+b.b2=1

def Birth.cycle (b : Birth) : Birth := ⟨b.b1,b.b2,b.b0,b.relief⟩

theorem birth_cycle_valid (b : Birth) (h : b.Valid) : b.cycle.Valid := by
  unfold Birth.Valid Birth.cycle at *
  grind

def birthPoint (f : Facet) (b : Birth) : J3 :=
  birthApex f.p0 f.p1 f.p2 f.normal b.b0 b.b1 b.b2 b.relief

def BirthReference (f : Facet) (b : Birth) (v : J3) : Prop :=
  v.x.value=b.b0*f.p0.x.value+b.b1*f.p1.x.value+b.b2*f.p2.x.value ∧
  v.y.value=b.b0*f.p0.y.value+b.b1*f.p1.y.value+b.b2*f.p2.y.value ∧
  v.z.value=b.b0*f.p0.z.value+b.b1*f.p1.z.value+b.b2*f.p2.z.value+b.relief ∧
  Stationary v

theorem birth_reference (f : Facet) (b : Birth) (hf : Good f) (hb : b.Valid) :
    BirthReference f b (birthPoint f b) := by
  rcases hf with ⟨h0,h1,h2,hn,hd,hi,hj⟩
  rcases hb with ⟨hb0,hb1,hb2,hbs⟩
  have he := difference_stationary f.p1 f.p0 h1 h0
  have hg := difference_stationary f.p2 f.p0 h2 h0
  have hie := incidence_zero_slope _ _ he hn hi
  have hij := incidence_zero_slope _ _ hg hn hj
  have hu := unit_jet f.normal hn
  exact birth_reference_and_zero f.p0 f.p1 f.p2 f.normal b.b0 b.b1 b.b2 b.relief
    h0 h1 h2 hd hi hie hj hij hu.1 hu.2 hb0 hb1 hb2 hbs

theorem reference_cycle (f : Facet) (b : Birth) (v : J3) (h : BirthReference f b v) :
    BirthReference f.cycle b.cycle v := by
  unfold BirthReference Facet.cycle Birth.cycle at *
  grind

def area (f : Facet) : Jet :=
  physicalArea (difference f.p1 f.p0) (difference f.p2 f.p0) f.normal

theorem area_value (f : Facet) : (area f).value=f.det/f.normal.z.value := by
  unfold area physicalArea Jet.div Jet.mul Jet.inv Facet.det
  grind

theorem area_cycle (f : Facet) : area f.cycle=area f := by
  have hv : (area f.cycle).value=(area f).value := by
    rw [area_value,area_value,cycle_det]
    rfl
  have hd : (area f.cycle).slope=(area f).slope := by
    unfold area Facet.cycle physicalArea projectedArea difference Jet.div Jet.mul Jet.inv Jet.add Jet.neg
    grind
  cases he : area f.cycle
  cases hf : area f
  simp only [he,hf] at hv hd
  cases hv
  cases hd
  rfl

theorem area_nonzero (f : Facet) (hf : Good f) : (area f).value≠0 := by
  have hc := hf.2.2.2.1.1
  have hd := hf.2.2.2.2.1
  rw [area_value]
  grind

theorem area_factor (f : Facet) (hf : Good f) :
    (area f).slope=(gradientSquare f.normal/2)*(area f).value := by
  have he := difference_stationary f.p1 f.p0 hf.2.1 hf.1
  have hg := difference_stationary f.p2 f.p0 hf.2.2.1 hf.1
  have hc := hf.2.2.2.1.1
  have hnz : f.normal.z.value≠0 := by grind
  exact parent_area_factor _ _ _ _ he hg hnz hf.2.2.2.1.2.2.2

def sideNormal (f : Facet) (b : Birth) : J3 :=
  let edge := difference f.p2 f.p1
  emittedNormal edge f.normal b.relief
    (side b.b0 b.relief (area f) f.normal.z (edgeK edge f.normal) (edgeQ edge))

/-- Full side normal output for the edge opposite p0. -/
theorem side_normal (f : Facet) (b : Birth) (hf : Good f) (hb : b.Valid) :
    let n := sideNormal f b
    let k := b.relief/(b.b0*(area f).value)
    n.x.value=f.normal.x.value+k*(f.p2.y.value-f.p1.y.value) ∧
    n.y.value=f.normal.y.value-k*(f.p2.x.value-f.p1.x.value) ∧
    n.z.value=f.normal.z.value ∧ NormalForm n := by
  have hedge := difference_stationary f.p2 f.p1 hf.2.2.1 hf.2.1
  have hinc : (incidence (difference f.p2 f.p1) f.normal).value=0 := by
    have hi := hf.2.2.2.2.2.1
    have hj := hf.2.2.2.2.2.2
    unfold incidence difference Jet.add Jet.mul Jet.neg at *
    grind
  have h := emitted_normal_reference_and_form (difference f.p2 f.p1) f.normal b.b0 b.relief (area f)
    hedge hf.2.2.2.1 hinc hb.1 (area_nonzero f hf) (area_factor f hf)
  dsimp only at h ⊢
  have hdx : (difference f.p2 f.p1).x.value=f.p2.x.value-f.p1.x.value := by
    unfold difference Jet.add Jet.neg
    grind
  have hdy : (difference f.p2 f.p1).y.value=f.p2.y.value-f.p1.y.value := by
    unfold difference Jet.add Jet.neg
    grind
  simpa only [sideNormal,hdx,hdy] using h

def child (f : Facet) (b : Birth) (v : J3) : Facet := ⟨f.p1,f.p2,v,sideNormal f b⟩

/-- Projected double areas multiply by the actual positive barycentric entry. -/
theorem child_det (f : Facet) (b : Birth) (v : J3)
    (hb : b.Valid) (hv : BirthReference f b v) : (child f b v).det=b.b0*f.det := by
  have hsum := hb.2.2.2
  rcases hv with ⟨hx,hy,hz,hv⟩
  unfold child Facet.det projectedArea difference Jet.add Jet.mul Jet.neg
  rw [hx,hy]
  grind

/-- Incidence is proved from the emitted reference normal, the exact apex
weights, and the area quotient. No child correctness certificate is assumed. -/
theorem child_good (f : Facet) (b : Birth) (v : J3)
    (hf : Good f) (hb : b.Valid) (hv : BirthReference f b v) : Good (child f b v) := by
  obtain ⟨hnx,hny,hnz,hnform⟩ := side_normal f b hf hb
  have hc := hf.2.2.2.1.1
  have hdet := hf.2.2.2.2.1
  have hi := hf.2.2.2.2.2.1
  have hj := hf.2.2.2.2.2.2
  have harea := area_value f
  have harea0 := area_nonzero f hf
  have hbeta := hb.1
  have hsum := hb.2.2.2
  have hscale : (b.relief/(b.b0*(area f).value))*b.b0*(area f).value=b.relief := by grind
  have hD : (area f).value*f.normal.z.value=f.det := by grind
  have hchildD := child_det f b v hb hv
  refine ⟨hf.2.1,hf.2.2.1,hv.2.2.2,hnform,?_,?_,?_⟩
  · rw [hchildD]
    intro hz
    rcases Field.of_mul_eq_zero hz with h | h
    · exact hbeta h
    · exact hdet h
  · change (incidence (difference f.p2 f.p1) (sideNormal f b)).value=0
    unfold incidence difference Jet.add Jet.mul Jet.neg at hi hj ⊢
    rw [hnx,hny,hnz]
    grind
  · change (incidence (difference v f.p1) (sideNormal f b)).value=0
    rcases hv with ⟨hx,hy,hz,hstat⟩
    unfold incidence difference Jet.add Jet.mul Jet.neg at hi hj ⊢
    rw [hnx,hny,hnz,hx,hy,hz]
    unfold Facet.det projectedArea difference Jet.add Jet.mul Jet.neg at hD
    clear harea hc hdet harea0 hchildD hnform hstat hbeta
    grind

/-- All three new facets are the actual stellar side outputs. -/
def split (f : Facet) (b : Birth) : List Facet :=
  let v := birthPoint f b
  [child f b v,child f.cycle b.cycle v,child f.cycle.cycle b.cycle.cycle v]

theorem split_good (f : Facet) (b : Birth) (hf : Good f) (hb : b.Valid) :
    ∀ g, g∈split f b → Good g := by
  have hv := birth_reference f b hf hb
  have hf1 := cycle_good f hf
  have hf2 := cycle_good f.cycle hf1
  have hb1 := birth_cycle_valid b hb
  have hb2 := birth_cycle_valid b.cycle hb1
  have hv1 := reference_cycle f b (birthPoint f b) hv
  have hv2 := reference_cycle f.cycle b.cycle (birthPoint f b) hv1
  intro g hg
  simp only [split,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact child_good f b _ hf hb hv
  · exact child_good f.cycle b.cycle _ hf1 hb1 hv1
  · exact child_good f.cycle.cycle b.cycle.cycle _ hf2 hb2 hv2

structure Step where
  facetIndex : Nat
  birth : Birth
  deriving Repr

/-- Executable edit of the current facet list; an absent parent fails. -/
def step (fs : List Facet) (s : Step) : Option (List Facet) := do
  let f ← fs[s.facetIndex]?
  return fs.take s.facetIndex ++ split f s.birth ++ fs.drop (s.facetIndex+1)

def history : List Facet → List Step → Option (List Facet)
  | fs,[] => some fs
  | fs,s::ss => do history (← step fs s) ss

theorem step_good (fs : List Facet) (s : Step) (out : List Facet)
    (hf : ∀ f, f∈fs → Good f) (hs : s.birth.Valid) (ho : step fs s=some out) :
    ∀ f, f∈out → Good f := by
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

/-- Complete point+normal induction for every finite independent-relief history. -/
theorem history_good (fs : List Facet) (ss : List Step) (out : List Facet)
    (hf : ∀ f, f∈fs → Good f) (hs : ∀ s, s∈ss → s.birth.Valid)
    (ho : history fs ss=some out) : ∀ f, f∈out → Good f := by
  induction ss generalizing fs with
  | nil => cases Option.some.inj ho; exact hf
  | cons s ss ih =>
    unfold history at ho
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp ho
    apply ih mid (step_good fs s mid hf (hs s (by simp)) hm)
    · intro t ht
      exact hs t (by simp [ht])
    · exact ho

end ConvexUnfolding.SectionC.StellarHistoryJet
