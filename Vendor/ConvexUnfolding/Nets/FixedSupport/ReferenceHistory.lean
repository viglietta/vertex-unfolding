module

public import ConvexUnfolding.Polyhedron.Generator.FixedGuardConstruction
public import ConvexUnfolding.Polyhedron.MacroRawStellarConstruction

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Reference-parameter history of the inherited fixed geometry

A reference facet records only the three reference-parameter corner points.
Its corners carry footprint coordinates `x y : Rat` and a height `z` in an
arbitrary carrier `Z` (actual rational heights, or symbolic height forms).
`rhist ap` replays a schedule of births: pick a facet by index, rotate it by
the scheduled turn, and replace it by the three children through the apex
`(Σ b_i x_i, Σ b_i y_i, ap b0 b1 b2 z0 z1 z2 r)`, exactly in the child order of
the inherited `LiteralStellarHistory.split`.

Proved here:
* `rhist_map`: a carrier map commuting with `ap` commutes with the whole replay.
* `rhist_forall`: a corner predicate preserved by `ap` (for positive weights)
  holds on every output corner.
* `rhist_isSome`: success of a replay depends only on the scheduled indices.
* `cyclic_reference`: for oriented initial facets and positive births, the
  inherited `CyclicHistory.history` commutes with taking reference corners;
  the reference height of every birth is `Σ b_i z_i + relief` (this is the
  inherited `StellarHistoryJet.birth_reference`, propagated over the history).
* `fixed_reference`: for the actual macro execution and the actual 887-birth
  fixed schedule `fixedActions relief`, the reference corners of the inherited
  output are the replay `rhist ratAp macroRef (planItems relief)`, where
  `macroRef` is the relief-free macro reference data read from the inherited
  checked jet trace `MacroCircuitData.proposedTrace`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.CyclicHistory
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.StellarOrientation
open ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.StellarHistoryJet (Birth)

/-- A reference corner: footprint and a height in the carrier `Z`. -/
structure RPt (Z : Type) where
  x : Rat
  y : Rat
  z : Z
  deriving Repr, DecidableEq

/-- A reference facet: three reference corners in the facet's cyclic order. -/
structure RFacet (Z : Type) where
  p0 : RPt Z
  p1 : RPt Z
  p2 : RPt Z
  deriving Repr, DecidableEq

/-- One scheduled birth: facet index, turn, positive weights, height increment. -/
structure RItem (Z : Type) where
  idx : Nat
  turn : Turn
  b0 : Rat
  b1 : Rat
  b2 : Rat
  r : Z

variable {Z W : Type}

def RFacet.cycle (f : RFacet Z) : RFacet Z := ⟨f.p1,f.p2,f.p0⟩

def rrotate : Turn → RFacet Z → RFacet Z
  | .stay,f => f
  | .once,f => f.cycle
  | .twice,f => f.cycle.cycle

/-- Apex of a birth over a reference facet. -/
def rapex (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z) (f : RFacet Z) (it : RItem Z) : RPt Z :=
  ⟨it.b0*f.p0.x+it.b1*f.p1.x+it.b2*f.p2.x,it.b0*f.p0.y+it.b1*f.p1.y+it.b2*f.p2.y,
    ap it.b0 it.b1 it.b2 f.p0.z f.p1.z f.p2.z it.r⟩

/-- The three children, in the order of `LiteralStellarHistory.split`. -/
def rsplit (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z) (f : RFacet Z) (it : RItem Z) :
    List (RFacet Z) :=
  let v := rapex ap f it
  [⟨f.p1,f.p2,v⟩,⟨f.p2,f.p0,v⟩,⟨f.p0,f.p1,v⟩]

def rstep (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z) (fs : List (RFacet Z)) (it : RItem Z) :
    Option (List (RFacet Z)) := do
  let f ← fs[it.idx]?
  return fs.take it.idx ++ rsplit ap (rrotate it.turn f) it ++ fs.drop (it.idx+1)

def rhist (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z) :
    List (RFacet Z) → List (RItem Z) → Option (List (RFacet Z))
  | fs,[] => some fs
  | fs,it::its => do rhist ap (← rstep ap fs it) its

theorem rstep_eq (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z) (fs : List (RFacet Z)) (it : RItem Z) :
    rstep ap fs it=fs[it.idx]?.map
      (fun f => fs.take it.idx ++ rsplit ap (rrotate it.turn f) it ++ fs.drop (it.idx+1)) := by
  unfold rstep
  cases fs[it.idx]? <;> rfl

theorem rhist_cons (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z) (fs : List (RFacet Z))
    (it : RItem Z) (its : List (RItem Z)) :
    rhist ap fs (it::its)=(rstep ap fs it).bind (fun mid => rhist ap mid its) := rfl

/-- Rational heights: `Σ b_i z_i + r`. -/
def ratAp (b0 b1 b2 z0 z1 z2 r : Rat) : Rat := b0*z0+b1*z1+b2*z2+r

def RPt.map (φ : Z → W) (p : RPt Z) : RPt W := ⟨p.x,p.y,φ p.z⟩
def RFacet.map (φ : Z → W) (f : RFacet Z) : RFacet W := ⟨f.p0.map φ,f.p1.map φ,f.p2.map φ⟩
def RItem.map (φ : Z → W) (it : RItem Z) : RItem W := ⟨it.idx,it.turn,it.b0,it.b1,it.b2,φ it.r⟩

theorem rrotate_map (φ : Z → W) (t : Turn) (f : RFacet Z) :
    (rrotate t f).map φ=rrotate t (f.map φ) := by
  cases t <;> rfl

theorem rsplit_map (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z)
    (ap' : Rat → Rat → Rat → W → W → W → W → W) (φ : Z → W)
    (hφ : ∀ b0 b1 b2 z0 z1 z2 r, φ (ap b0 b1 b2 z0 z1 z2 r)=ap' b0 b1 b2 (φ z0) (φ z1) (φ z2) (φ r))
    (f : RFacet Z) (it : RItem Z) :
    (rsplit ap f it).map (RFacet.map φ)=rsplit ap' (f.map φ) (it.map φ) := by
  simp only [rsplit,rapex,List.map_cons,List.map_nil,RFacet.map,RPt.map,RItem.map,hφ]

theorem rstep_map (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z)
    (ap' : Rat → Rat → Rat → W → W → W → W → W) (φ : Z → W)
    (hφ : ∀ b0 b1 b2 z0 z1 z2 r, φ (ap b0 b1 b2 z0 z1 z2 r)=ap' b0 b1 b2 (φ z0) (φ z1) (φ z2) (φ r))
    (fs out : List (RFacet Z)) (it : RItem Z) (h : rstep ap fs it=some out) :
    rstep ap' (fs.map (RFacet.map φ)) (it.map φ)=some (out.map (RFacet.map φ)) := by
  rw [rstep_eq] at h ⊢
  obtain ⟨f,hget,he⟩ := Option.map_eq_some_iff.mp h
  subst he
  have hidx : (it.map φ).idx=it.idx := rfl
  have hturn : (it.map φ).turn=it.turn := rfl
  rw [hidx,hturn,List.getElem?_map,hget,Option.map_some,Option.map_some]
  rw [List.map_append,List.map_append,List.map_take,List.map_drop,rsplit_map ap ap' φ hφ,
    rrotate_map]

theorem rhist_map (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z)
    (ap' : Rat → Rat → Rat → W → W → W → W → W) (φ : Z → W)
    (hφ : ∀ b0 b1 b2 z0 z1 z2 r, φ (ap b0 b1 b2 z0 z1 z2 r)=ap' b0 b1 b2 (φ z0) (φ z1) (φ z2) (φ r))
    (fs : List (RFacet Z)) (its : List (RItem Z)) (out : List (RFacet Z))
    (h : rhist ap fs its=some out) :
    rhist ap' (fs.map (RFacet.map φ)) (its.map (RItem.map φ))=some (out.map (RFacet.map φ)) := by
  induction its generalizing fs with
  | nil => cases Option.some.inj h; rfl
  | cons it its ih =>
    unfold rhist at h
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp h
    have hmid := rstep_map ap ap' φ hφ fs mid it hm
    rw [List.map_cons,rhist_cons,hmid]
    exact ih mid ho

/-- A corner predicate holding at the three corners. -/
def RFacet.All (Q : Z → Prop) (f : RFacet Z) : Prop := Q f.p0.z ∧ Q f.p1.z ∧ Q f.p2.z

theorem rrotate_all (Q : Z → Prop) (t : Turn) (f : RFacet Z) (h : f.All Q) :
    (rrotate t f).All Q := by
  cases t
  · exact h
  · exact ⟨h.2.1,h.2.2,h.1⟩
  · exact ⟨h.2.2,h.1,h.2.1⟩

theorem rhist_forall (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z) (Q : Z → Prop)
    (hQ : ∀ b0 b1 b2 z0 z1 z2 r, 0<b0 → 0<b1 → 0<b2 → Q z0 → Q z1 → Q z2 → Q r →
      Q (ap b0 b1 b2 z0 z1 z2 r))
    (fs : List (RFacet Z)) (its : List (RItem Z)) (out : List (RFacet Z))
    (hfs : ∀ f, f∈fs → f.All Q)
    (hits : ∀ it, it∈its → 0<it.b0 ∧ 0<it.b1 ∧ 0<it.b2 ∧ Q it.r)
    (h : rhist ap fs its=some out) : ∀ f, f∈out → f.All Q := by
  induction its generalizing fs with
  | nil => cases Option.some.inj h; exact hfs
  | cons it its ih =>
    unfold rhist at h
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp h
    apply ih mid _ (fun j hj => hits j (by simp [hj])) ho
    unfold rstep at hm
    obtain ⟨f,hget,he⟩ := Option.bind_eq_some_iff.mp hm
    cases Option.some.inj he
    have hit := hits it (by simp)
    have hf := rrotate_all Q it.turn f (hfs f (List.mem_of_getElem? hget))
    have hv : Q (rapex ap (rrotate it.turn f) it).z :=
      hQ _ _ _ _ _ _ _ hit.1 hit.2.1 hit.2.2.1 hf.1 hf.2.1 hf.2.2 hit.2.2.2
    intro g hg
    simp only [List.mem_append] at hg
    rcases hg with (hl | hmid) | hr
    · exact hfs g (List.mem_of_mem_take hl)
    · simp only [rsplit,List.mem_cons,List.not_mem_nil,or_false] at hmid
      rcases hmid with rfl | rfl | rfl
      · exact ⟨hf.2.1,hf.2.2,hv⟩
      · exact ⟨hf.2.2,hf.1,hv⟩
      · exact ⟨hf.1,hf.2.1,hv⟩
    · exact hfs g (List.mem_of_mem_drop hr)

/-- Success of a replay depends only on the scheduled indices. -/
theorem rhist_isSome (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z)
    (fs : List (RFacet Z)) (its : List (RItem Z)) :
    (rhist ap fs its).isSome=indicesOk fs.length (its.map RItem.idx) := by
  induction its generalizing fs with
  | nil => rfl
  | cons it its ih =>
    simp only [List.map_cons,indicesOk]
    rw [rhist_cons,rstep_eq]
    by_cases hi : it.idx<fs.length
    · have hget : fs[it.idx]?=some fs[it.idx] := List.getElem?_eq_getElem hi
      rw [hget,Option.map_some,Option.bind_some,ih]
      have hl : (fs.take it.idx ++ rsplit ap (rrotate it.turn fs[it.idx]) it ++
          fs.drop (it.idx+1)).length=fs.length+2 := by
        simp only [rsplit,List.length_append,List.length_take,List.length_drop,List.length_cons,
          List.length_nil]
        omega
      rw [hl]
      simp [hi]
    · have hget : fs[it.idx]?=none := List.getElem?_eq_none (by omega)
      rw [hget]
      simp [hi]

/-! ### From the inherited cyclic history to reference corners -/

/-- Reference value of an expression point: its first-jet value. -/
def refPt (p : E3) : RPt Rat := ⟨(totalJet p.x).value,(totalJet p.y).value,(totalJet p.z).value⟩

def refFacet (f : EFacet) : RFacet Rat := ⟨refPt f.p0,refPt f.p1,refPt f.p2⟩

def refItem (a : Action) : RItem Rat :=
  ⟨a.facetIndex,a.turn,a.birth.b0,a.birth.b1,a.birth.b2,a.birth.relief⟩

theorem refFacet_rotate (t : Turn) (f : EFacet) : refFacet (rotate t f)=rrotate t (refFacet f) := by
  cases t <;> rfl

/-- One literal birth at the reference parameter (inherited `birth_reference`). -/
theorem refFacet_split (f : EFacet) (b : Birth) (it : RItem Rat) (hf : f.Good) (hb : b.Valid)
    (h0 : it.b0=b.b0) (h1 : it.b1=b.b1) (h2 : it.b2=b.b2) (hr : it.r=b.relief) :
    (LiteralStellarHistory.split f b).map refFacet=rsplit ratAp (refFacet f) it := by
  have hv := StellarHistoryJet.birth_reference f.jet b hf.2 hb
  rw [← birthPoint_jet] at hv
  obtain ⟨hx,hy,hz,_⟩ := hv
  have hx' : (totalJet (birthPoint f b).x).value=b.b0*(totalJet f.p0.x).value+
      b.b1*(totalJet f.p1.x).value+b.b2*(totalJet f.p2.x).value := hx
  have hy' : (totalJet (birthPoint f b).y).value=b.b0*(totalJet f.p0.y).value+
      b.b1*(totalJet f.p1.y).value+b.b2*(totalJet f.p2.y).value := hy
  have hz' : (totalJet (birthPoint f b).z).value=b.b0*(totalJet f.p0.z).value+
      b.b1*(totalJet f.p1.z).value+b.b2*(totalJet f.p2.z).value+b.relief := hz
  have hp : refPt (birthPoint f b)=rapex ratAp (refFacet f) it := by
    simp only [refPt,rapex,ratAp,refFacet]
    rw [hx',hy',hz',h0,h1,h2,hr]
  simp only [LiteralStellarHistory.split,List.map_cons,List.map_nil,rsplit]
  rw [← hp]
  rfl

theorem cyclic_step_reference (fs : List EFacet) (a : Action) (out : List EFacet)
    (hf : ∀ f, f∈fs → Oriented f) (hb : PositiveBirth a.birth) (ho : step fs a=some out) :
    rstep ratAp (fs.map refFacet) (refItem a)=some (out.map refFacet) := by
  unfold step at ho
  obtain ⟨f,hget,he⟩ := Option.bind_eq_some_iff.mp ho
  cases Option.some.inj he
  have hfo : Oriented (rotate a.turn f) := rotate_oriented a.turn f (hf f (List.mem_of_getElem? hget))
  have hsplit := refFacet_split (rotate a.turn f) a.birth (refItem a) hfo.1 (positive_valid _ hb)
    rfl rfl rfl rfl
  rw [rstep_eq]
  have hidx : (refItem a).idx=a.facetIndex := rfl
  have hturn : (refItem a).turn=a.turn := rfl
  rw [hidx,hturn,List.getElem?_map,hget,Option.map_some,Option.map_some]
  rw [List.map_append,List.map_append,List.map_take,List.map_drop,hsplit,refFacet_rotate]

theorem cyclic_reference (fs : List EFacet) (ss : List Action) (out : List EFacet)
    (hf : ∀ f, f∈fs → Oriented f) (hs : ∀ a, a∈ss → PositiveBirth a.birth)
    (ho : history fs ss=some out) :
    rhist ratAp (fs.map refFacet) (ss.map refItem)=some (out.map refFacet) := by
  induction ss generalizing fs with
  | nil => cases Option.some.inj ho; rfl
  | cons a ss ih =>
    unfold history at ho
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp ho
    have hstep := cyclic_step_reference fs a mid hf (hs a (by simp)) hm
    have hmid : ∀ f, f∈mid → Oriented f :=
      step_forward Oriented rotate_oriented (fun f b hb hf => split_oriented f b hf hb)
        fs a mid hf (hs a (by simp)) hm
    rw [List.map_cons,rhist_cons,hstep]
    exact ih mid hmid (fun t ht => hs t (by simp [ht])) ho

/-! ### The actual macro and the actual fixed schedule -/

/-- Reference corners of a jet facet. -/
def jetRef (f : StellarHistoryJet.Facet) : RFacet Rat :=
  ⟨⟨f.p0.x.value,f.p0.y.value,f.p0.z.value⟩,⟨f.p1.x.value,f.p1.y.value,f.p1.z.value⟩,
    ⟨f.p2.x.value,f.p2.y.value,f.p2.z.value⟩⟩

/-- The relief-free macro reference data from the inherited checked jet trace. -/
def macroRef : List (RFacet Rat) :=
  (MacroCircuitData.facets MacroCircuitData.proposedTrace).map jetRef

theorem macro_reference (env : List Node) (hrun : run [] MacroCircuitData.program=some env) :
    (MacroCircuitLift.facets env).map refFacet=macroRef ∧
      ∀ f, f∈MacroCircuitLift.facets env → Oriented f := by
  obtain ⟨env',hr',hj,ho⟩ := MacroRawStellarConstruction.macro_execution
  have he : env=env' := Option.some.inj (hrun.symm.trans hr')
  subst he
  have hc := run_correct [] MacroCircuitData.program env (by simp) hrun
  refine ⟨?_,ho⟩
  have hfj := MacroCircuitLift.facets_jets env hc
  rw [hj] at hfj
  have hcomp : refFacet=jetRef ∘ EFacet.jet := rfl
  rw [hcomp,← List.map_map,hfj]
  rfl

/-- Plan items with an arbitrary height increment per birth index. -/
def planItemsFrom (r : Nat → Z) : Nat → List Recipe → List (RItem Z)
  | _,[] => []
  | k,rc::rcs =>
    let c := coefficientAt coefficients rc.coefficient rc.swap
    ⟨rc.address.facetIndex,rc.address.turn,c.b0,c.b1,c.b2,r k⟩ :: planItemsFrom r (k+1) rcs

def planItems (r : Nat → Z) : List (RItem Z) := planItemsFrom r 0 plan

theorem actions_refItems (relief : Nat → Rat) (k : Nat) (rs : List Recipe) :
    (actions coefficients relief k rs).map refItem=planItemsFrom relief k rs := by
  induction rs generalizing k with
  | nil => rfl
  | cons rc rcs ih =>
    simp only [actions,List.map_cons,planItemsFrom,ih]
    rfl

theorem planItemsFrom_map (r : Nat → Z) (φ : Z → W) (k : Nat) (rs : List Recipe) :
    (planItemsFrom r k rs).map (RItem.map φ)=planItemsFrom (fun j => φ (r j)) k rs := by
  induction rs generalizing k with
  | nil => rfl
  | cons rc rcs ih =>
    simp only [planItemsFrom,List.map_cons,ih]
    rfl

theorem planItemsFrom_idx (r : Nat → Z) (s : Nat → W) (k : Nat) (rs : List Recipe) :
    (planItemsFrom r k rs).map RItem.idx=(planItemsFrom s k rs).map RItem.idx := by
  induction rs generalizing k with
  | nil => rfl
  | cons rc rcs ih => simp only [planItemsFrom,List.map_cons,ih]

theorem planItemsFrom_positive (r : Nat → Z) (k : Nat) (rs : List Recipe) :
    ∀ it, it∈planItemsFrom r k rs → 0<it.b0 ∧ 0<it.b1 ∧ 0<it.b2 ∧ ∃ j, it.r=r j := by
  induction rs generalizing k with
  | nil => simp [planItemsFrom]
  | cons rc rcs ih =>
    intro it hit
    simp only [planItemsFrom,List.mem_cons] at hit
    rcases hit with rfl | hit
    · have hp := coefficientAt_positive coefficients coefficients_positive rc.coefficient rc.swap
      exact ⟨hp.1,hp.2.1,hp.2.2.1,k,rfl⟩
    · exact ih (k+1) it hit

/-- Lemma 1, reference level: the inherited fixed geometry at the reference
parameter is the explicit replay of the 887 births over the macro data, with
the birth's relief as the height increment, for every relief function. -/
theorem fixed_reference (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (relief : Nat → Rat) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env) (fixedActions relief)=some out) :
    rhist ratAp macroRef (planItems relief)=some (out.map refFacet) := by
  obtain ⟨hm,ho⟩ := macro_reference env hrun
  have h := cyclic_reference (MacroCircuitLift.facets env) (fixedActions relief) out ho
    (fixed_actions_positive relief) hh
  rw [hm] at h
  have hi : (fixedActions relief).map refItem=planItems relief := actions_refItems relief 0 plan
  rw [hi] at h
  exact h

end ConvexUnfolding.SectionH.FixedSupport
