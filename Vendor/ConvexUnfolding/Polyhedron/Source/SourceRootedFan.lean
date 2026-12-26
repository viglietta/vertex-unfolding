module

public import ConvexUnfolding.Polyhedron.Source.SourceRootAdapter
public import ConvexUnfolding.Polyhedron.Source.SourceMomentBounds

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
The literal independent source fan with explicit boundary expression payloads.
The actual macro roots retain their ASTs. Source intersections still use only
their two independent plane rows, exactly as in source_family. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceRootedFan
open Lean.Grind
open ConvexUnfolding.RationalArea
open DividedDifference ExprSafety PointwiseEvaluation LiteralStellarBirth
  LiteralBodyCertificate StellarOrientation AnalyticCircuit PointwiseSpatialArea
  SourceRootAdapter SourceFanGeometry SourcePlaneLiteral SourceFanJets
  SourceReferenceGradients SourceReferenceCurvature SourceHeightCompiler SourceTargets
  SourceConstructor SourcePlacement SourcePlacementInputs SourceFinitePrecision SourceMomentBounds
  CircuitProgram MacroCircuitLift

def rootedLeft (r0 previous current n : E3) : EFacet := ⟨previous,r0,current,n⟩
def rootedRight (r1 previous current n : E3) : EFacet := ⟨r1,previous,current,reflectX n⟩
def rootedBase (r0 r1 previous n : E3) : EFacet := ⟨r0,r1,previous,n⟩

def rootedFan (r0 r1 previous : E3) (g : Gradient) : List Gradient → List EFacet
  | [] => [rootedBase r0 r1 previous (normal g.1 g.2)]
  | h::hs =>
      let p := sourcePoint g.1 g.2 h.1 h.2
      rootedLeft r0 previous p (normal g.1 g.2)::
        rootedRight r1 previous p (normal g.1 g.2)::rootedFan r0 r1 p h hs

theorem rootedFan_length (r0 r1 previous : E3) (g : Gradient) (gs : List Gradient) :
    (rootedFan r0 r1 previous g gs).length=2*gs.length+1 := by
  induction gs generalizing previous g with
  | nil => rfl
  | cons h hs ih => simp only [rootedFan,List.length_cons,ih]; omega

theorem rootedFan_constant (previous : E3) (g : Gradient) (gs : List Gradient) :
    rootedFan root0 root1 previous g gs=fan previous g gs := by
  induction gs generalizing previous g with
  | nil => rfl
  | cons h hs ih => simp only [rootedFan,fan,ih]; rfl

theorem rootedFan_jets (a b p q : E3) (g : Gradient) (gs : List Gradient)
    (ha : a.jet=root0.jet) (hb : b.jet=root1.jet) (hp : p.jet=q.jet) :
    (rootedFan a b p g gs).map EFacet.jet=(fan q g gs).map EFacet.jet := by
  induction gs generalizing p q g with
  | nil =>
    simp only [rootedFan,fan,List.map_cons,List.map_nil,rootedBase,base,EFacet.jet,ha,hb,hp]
  | cons h hs ih =>
    have ht := ih (sourcePoint g.1 g.2 h.1 h.2) (sourcePoint g.1 g.2 h.1 h.2) h rfl
    simp only [rootedFan,fan,List.map_cons,rootedLeft,rootedRight,left,right,EFacet.jet,ha,hb,hp,ht]

theorem rootedFan_values (u : Rat) (a b p q : E3) (g : Gradient) (gs : List Gradient)
    (ha : a.value u=root0.value u) (hb : b.value u=root1.value u) (hp : p.value u=q.value u) :
    (rootedFan a b p g gs).map (fun f => f.value u)=(fan q g gs).map (fun f => f.value u) := by
  induction gs generalizing p q g with
  | nil =>
    simp only [rootedFan,fan,List.map_cons,List.map_nil,rootedBase,base,EFacet.value,ha,hb,hp]
  | cons h hs ih =>
    have ht := ih (sourcePoint g.1 g.2 h.1 h.2) (sourcePoint g.1 g.2 h.1 h.2) h rfl
    simp only [rootedFan,fan,List.map_cons]
    rw [ht]
    simp only [rootedLeft,rootedRight,left,right,EFacet.value,ha,hb,hp]

theorem rootedFan_normals (a b p q : E3) (g : Gradient) (gs : List Gradient) :
    (rootedFan a b p g gs).map EFacet.normal=(fan q g gs).map EFacet.normal := by
  induction gs generalizing p q g with
  | nil => rfl
  | cons h hs ih =>
    have ht := ih (sourcePoint g.1 g.2 h.1 h.2) (sourcePoint g.1 g.2 h.1 h.2) h
    simp only [rootedFan,fan,List.map_cons,rootedLeft,rootedRight,left,right,ht]

theorem rootedFan_safe (a b p q : E3) (g : Gradient) (gs : List Gradient)
    (ha : a.Safe) (hb : b.Safe) (hp : p.Safe)
    (hf : ∀f, f∈fan q g gs → f.Safe) :
    ∀f, f∈rootedFan a b p g gs → f.Safe := by
  induction gs generalizing p q g with
  | nil =>
    have hn := (hf (base q (normal g.1 g.2)) (by simp [fan])).2.2.2
    intro f hfm
    have he : f=rootedBase a b p (normal g.1 g.2) := List.mem_singleton.mp hfm
    subst f
    exact ⟨ha,hb,hp,hn⟩
  | cons h hs ih =>
    let t := sourcePoint g.1 g.2 h.1 h.2
    let n := normal g.1 g.2
    have hl := hf (left q t n) (by simp [fan,t,n])
    have hr := hf (right q t n) (by simp [fan,t,n])
    have ht := ih t t h hl.2.2.1 (fun f hm => hf f
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
    intro f hfm
    change f∈rootedLeft a p t n::rootedRight b p t n::rootedFan a b t h hs at hfm
    rcases List.mem_cons.mp hfm with rfl|hfm
    · exact ⟨hp,ha,hl.2.2.1,hl.2.2.2⟩
    · rcases List.mem_cons.mp hfm with rfl|hfm
      · exact ⟨hb,hp,hl.2.2.1,hr.2.2.2⟩
      · exact ht f hfm

theorem oriented_of_equal_jet (f g : EFacet) (hf : f.Safe) (hj : f.jet=g.jet)
    (hg : Oriented g) : Oriented f := by
  refine ⟨⟨hf,?_⟩,?_⟩
  · rw [hj]
    exact hg.1.2
  · rw [area_jet,hj,←area_jet]
    exact hg.2

theorem rootedFan_oriented (a b p q : E3) (g : Gradient) (gs : List Gradient)
    (ha : a.Safe) (hb : b.Safe) (hp : p.Safe)
    (haj : a.jet=root0.jet) (hbj : b.jet=root1.jet) (hpj : p.jet=q.jet)
    (hf : ∀f, f∈fan q g gs → Oriented f) :
    ∀f, f∈rootedFan a b p g gs → Oriented f := by
  have hs := rootedFan_safe a b p q g gs ha hb hp (fun f hm => (hf f hm).1.1)
  have hj := rootedFan_jets a b p q g gs haj hbj hpj
  intro f hfm
  have hmem : f.jet∈(fan q g gs).map EFacet.jet := by
    rw [←hj]
    exact List.mem_map.mpr ⟨f,hfm,rfl⟩
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hmem
  exact oriented_of_equal_jet f t (hs f hfm) he.symm (hf t ht)

/-- A domain certificate for the actual rooted AST supplies the safety of
all independent source intersections also in the constant-root presentation.
The only changed previous corner is separately required to be defined. -/
theorem rootedFan_defined_transfer (u : Rat) (a b p q : E3) (g : Gradient) (gs : List Gradient)
    (hq : q.DefinedAt u) (hd : ∀f, f∈rootedFan a b p g gs → f.DefinedAt u) :
    ∀f, f∈fan q g gs → f.DefinedAt u := by
  induction gs generalizing p q g with
  | nil =>
    have hn := (hd (rootedBase a b p (normal g.1 g.2)) (by simp [rootedFan])).2.2.2
    intro f hfm
    have he : f=base q (normal g.1 g.2) := List.mem_singleton.mp hfm
    subst f
    exact ⟨⟨True.intro,True.intro,True.intro⟩,⟨True.intro,True.intro,True.intro⟩,hq,hn⟩
  | cons h hs ih =>
    let t := sourcePoint g.1 g.2 h.1 h.2
    let n := normal g.1 g.2
    have hl := hd (rootedLeft a p t n) (by simp [rootedFan,t,n])
    have hr := hd (rootedRight b p t n) (by simp [rootedFan,t,n])
    have ht := ih t t h hl.2.2.1 (fun f hm => hd f
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
    intro f hfm
    change f∈left q t n::right q t n::fan t h hs at hfm
    rcases List.mem_cons.mp hfm with rfl|hfm
    · exact ⟨hq,⟨True.intro,True.intro,True.intro⟩,hl.2.2.1,hl.2.2.2⟩
    · rcases List.mem_cons.mp hfm with rfl|hfm
      · exact ⟨⟨True.intro,True.intro,True.intro⟩,hq,hl.2.2.1,hr.2.2.2⟩
      · exact ht f hfm

/-- Full pointwise geometry uses the actual rooted fan's own computed domain;
there is no assumption comparing it to a different certificate's domain. -/
theorem checked_rooted_flat_spatial_area (s y : Rat) (a b p : E3) (g : Gradient) (gs : List Gradient)
    (cert : Certificate) (hc : checkBody (rootedFan a b p g gs)=some cert)
    (hu : InDomain cert.domain (s*s))
    (ha : a.value (s*s)=root0.value (s*s)) (hb : b.value (s*s)=root1.value (s*s))
    (hp : p.value (s*s)=(flatRoot y).value (s*s))
    (hfirst : g.1/2+g.2*y=0) (hlast : (terminal g gs).1=0) :
    ∀f, f∈rootedFan a b p g gs →
      PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
      (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
      0<value (s*s) (physicalArea f) ∧
      IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
      ∀A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  have hd := body_defined _ cert hc (s*s) hu
  have hd' := rootedFan_defined_transfer (s*s) a b p (flatRoot y) g gs
    ⟨True.intro,True.intro,True.intro⟩ hd
  have hn := MacroSeedSafety.checked_normal_nonzero _ cert hc (s*s) hu
  have hn' : ∀f, f∈fan (flatRoot y) g gs → value (s*s) f.normal.z≠0 := by
    intro f hf
    have hm : f.normal∈(rootedFan a b p g gs).map EFacet.normal := by
      rw [rootedFan_normals a b p (flatRoot y) g gs]
      exact List.mem_map.mpr ⟨f,hf,rfl⟩
    obtain ⟨t,ht,he⟩ := List.mem_map.mp hm
    rw [←he]
    exact hn t ht
  have hg := fan_good s (flatRoot y) g gs rfl
    (flatRoot_incidence (s*s) y g.1 g.2 hfirst) hlast hd' hn'
  have hvalues := rootedFan_values (s*s) a b p (flatRoot y) g gs ha hb hp
  have hactual : ∀f, f∈rootedFan a b p g gs → PointwiseStellarAlgebra.Good s (f.value (s*s)) := by
    intro f hf
    have hm : f.value (s*s)∈(fan (flatRoot y) g gs).map (fun t => t.value (s*s)) := by
      rw [←hvalues]
      exact List.mem_map.mpr ⟨f,hf,rfl⟩
    obtain ⟨t,ht,he⟩ := List.mem_map.mp hm
    rw [←he]
    exact hg t ht
  exact literal_history_spatial_area s (rootedFan a b p g gs) []
    (rootedFan a b p g gs) cert hactual rfl hc hu

def macroSourceFan (env : List Node) (T L : Nat) (weights : List Nat) (bits : Nat) : List EFacet :=
  rootedFan (macroRoot0 env) (macroRoot1 env) (macroRoot2 env)
    (firstGradient (rootY,0) (sourceHeights T L weights bits))
    (tailGradients (rootY,0) (sourceHeights T L weights bits))

theorem macroSourceFan_length (env : List Node) (T L : Nat) (weights : List Nat) (bits : Nat) :
    (macroSourceFan env T L weights bits).length=2*weights.length+1 := by
  rw [macroSourceFan,rootedFan_length,tailGradients_length,sourceHeights_length]

theorem actual_heights_order (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (bits : Nat) :
    YOrder (rootY,0) (sourceHeights T L weights bits) :=
  heightSamples_order (rootY,0) (sourceReliefs T L weights bits)
    (roundedInputs_order rootY bits (sourceTargets T L weights)
      (targets_ordered nu T (weightedSources T L weights) rootY
        (weightedSources_ordered T L weights hN hT)))

theorem macroSourceFan_oriented (env : List Node) (hr : run [] MacroCircuitData.program=some env)
    (T L : Nat) (weights : List Nat) (hN : 0<weights.length) (hT : 0<T)
    (hw : ∀w, w∈weights → 0<w) (hs : weights.sum=3*T) :
    ∀f, f∈macroSourceFan env T L weights (initialBits T weights.length L) → Oriented f := by
  have hsafe := macro_roots_safe env hr
  have hj := macro_roots_jet env hr
  have ho := actual_heights_order T L weights hN hT (initialBits T weights.length L)
  have hk := heightSamples_positive_curvatures (rootY,0)
    (sourceReliefs T L weights (initialBits T weights.length L))
    (source_curvatures_positive T L weights hN hT hw hs)
  exact rootedFan_oriented (macroRoot0 env) (macroRoot1 env) (macroRoot2 env) (flatRoot rootY)
    _ _ hsafe.1 hsafe.2.1 hsafe.2.2.1 hj.1 hj.2.1 hj.2.2.1
    (curvature_fan_oriented rootY _ ho hk)

/-- Actual macro execution and valid literal source input produce a checked
source fan with the exact macro root ASTs, and every area is the positive,
unique spatial area throughout its own computed domain. -/
theorem macro_source_spatial_certificate (env : List Node)
    (hr : run [] MacroCircuitData.program=some env)
    (T L : Nat) (weights : List Nat) (hN : 0<weights.length) (hT : 0<T)
    (hw : ∀w, w∈weights → 0<w) (hs : weights.sum=3*T) :
    let fs := macroSourceFan env T L weights (initialBits T weights.length L)
    ∃cert, checkBody fs=some cert ∧ SemanticBounds fs cert ∧ fs.length=2*weights.length+1 ∧
      ∀s, InDomain cert.domain (s*s) → ∀f, f∈fs →
        PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
        (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
        0<value (s*s) (physicalArea f) ∧
        IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
        ∀A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  dsimp only
  obtain ⟨cert,hc⟩ := checkBody_complete _ (macroSourceFan_oriented env hr T L weights hN hT hw hs)
  refine ⟨cert,hc,checkBody_sound _ cert hc,macroSourceFan_length env T L weights _,?_⟩
  intro s hu
  have hv := macro_roots_value env hr (s*s)
  have ho := actual_heights_order T L weights hN hT (initialBits T weights.length L)
  exact checked_rooted_flat_spatial_area s rootY _ _ _ _ _ cert hc hu hv.1 hv.2.1 hv.2.2.1
    (initial_boundary rootY _ ho) (terminal_x_zero (rootY,0) _)

open Std PointwiseAreaTransfer ConvexUnfolding.RationalTriangleTransfer
variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem macro_source_field_spatial_certificate (env : List Node)
    (hr : run [] MacroCircuitData.program=some env)
    (T L : Nat) (weights : List Nat) (hN : 0<weights.length) (hT : 0<T)
    (hw : ∀w, w∈weights → 0<w) (hs : weights.sum=3*T) :
    let fs := macroSourceFan env T L weights (initialBits T weights.length L)
    ∃cert, checkBody fs=some cert ∧ SemanticBounds fs cert ∧ fs.length=2*weights.length+1 ∧
      ∀s, InDomain cert.domain (s*s) → ∀f, f∈fs →
        0<embed (K:=K) (value (s*s) (physicalArea f)) ∧
        IsFieldSpatialArea s f (embed (K:=K) (value (s*s) (physicalArea f))) ∧
        ∀A : K, IsFieldSpatialArea s f A → A=embed (value (s*s) (physicalArea f)) := by
  dsimp only
  obtain ⟨cert,hc,hsem,hlen,hspatial⟩ := macro_source_spatial_certificate env hr T L weights hN hT hw hs
  refine ⟨cert,hc,hsem,hlen,?_⟩
  intro s hu f hf
  have h := hspatial s hu f hf
  exact spatial_area_transfer s f _ h.2.2.1 h.2.2.2.1

end ConvexUnfolding.SectionC.SourceRootedFan
