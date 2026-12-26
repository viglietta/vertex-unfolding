module

public import ConvexUnfolding.Polyhedron.Source.SourceReferenceSplice

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
One computed certificate for the actual interleaved fixed/source body. Its own
domain supplies all source and fixed safety; no intersection or comparison of
independently computed certificate domains is a premise. Global supporting
halfspaces, final convexity, and mask fibers are separate obligations. -/

@[expose] public section
namespace ConvexUnfolding.SectionD.SourceAggregateCertificate
open ConvexUnfolding.SectionC
open ExprSafety LiteralStellarBirth LiteralStellarHistory LiteralBodyCertificate
  HistoryPlan KeyedInterpreter DictionaryAlgebra SourceFanGeometry SourcePlaneLiteral
  SourceRootedFan SourceReferenceGradients SourceRows SourceOverlay SourceReferenceSplice
  LookupAssociation FixedAssociation FixedSourceBoundary SourceRootAdapter
  CircuitProgram SourceConstructor SourceFinitePrecision SourcePlacement SourceHeightCompiler
  ReferenceOrderData ReferenceOrderChecks ReferenceEmission ReorderedEmission ReorderedSpatial
  FixedGuardConstruction FixedGuardData FaceRenaming CyclicHistory
  AnalyticCircuit PointwiseEvaluation PointwiseSpatialArea StellarOrientation
  PointwiseStellarHistory MacroSeedSafety MacroSeedInputSafety MacroRawStellarConstruction
open PairedHistory (Cell)

theorem fixed_reference_oriented (env : List Node) (relief : Nat → Rat)
    (cs : List Cell) (hlen : cs.length=1798)
    (hr : run [] MacroCircuitData.program=some env)
    (ho : CyclicHistory.history (MacroCircuitLift.facets env) (fixedActions relief)=some (cs.map Cell.facet)) :
    ∀f, f∈(referenceCells cs hlen).map Cell.facet → Oriented f := by
  have hg := CyclicHistory.history_oriented _ _ _ (macro_seed_oriented env hr)
    (fixed_actions_positive relief) ho
  have href := reorder_forward cs hlen forward ReferenceEmission.turn Oriented rotate_oriented
    (fun c hc => hg c.facet (List.mem_map.mpr ⟨c,hc,rfl⟩))
  intro f hf
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hf
  exact href c hc

/-- The removed root's original AST is defined for every parameter and has
vertical normal exactly one. It can therefore restore backward fixed-history
coverage without introducing another certificate. -/
theorem root_safety (env : List Node) (hr : run [] MacroCircuitData.program=some env) (u : Rat) :
    (rootFacet env).DefinedAt u ∧ value u (rootFacet env).normal.z≠0 := by
  have hd := macro_roots_defined env hr u
  refine ⟨⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2⟩,?_⟩
  have hv := (macro_roots_value env hr u).2.2.2
  have hz := congrArg (fun p => p.z) hv
  change value u (macroNormal0 env).z=1 at hz
  change value u (macroNormal0 env).z≠0
  rw [hz]
  decide

theorem root_or_tail {α : Type u} (xs : List α) (a : α) (hh : xs[0]?=some a)
    (x : α) (hx : x∈xs) : x=a ∨ x∈xs.drop 1 := by
  cases xs with
  | nil => simp at hh
  | cons b bs =>
    have he : b=a := Option.some.inj hh
    simpa only [List.drop_succ_cons,List.drop_zero,he,List.mem_cons] using hx

/-- Ordinary geometry of the complete fixed reference output from safety
alone. The aggregate certificate supplies these hypotheses at its own domain. -/
theorem fixed_reference_good_from_safety (s : Rat) (env : List Node) (relief : Nat → Rat)
    (cs : List Cell) (hlen : cs.length=1798)
    (hr : run [] MacroCircuitData.program=some env)
    (ho : CyclicHistory.history (MacroCircuitLift.facets env) (fixedActions relief)=some (cs.map Cell.facet))
    (hd : ∀f, f∈(referenceCells cs hlen).map Cell.facet → f.DefinedAt (s*s))
    (hn : ∀f, f∈(referenceCells cs hlen).map Cell.facet → value (s*s) f.normal.z≠0) :
    ∀f, f∈(referenceCells cs hlen).map Cell.facet → PointwiseStellarAlgebra.Good s (f.value (s*s)) := by
  have hc := reorder_backward cs hlen forward backward ReferenceEmission.turn forward_backward
    (fun f => f.DefinedAt (s*s) ∧ value (s*s) f.normal.z≠0)
    (fun r f h => ⟨(rotate_defined_iff r f (s*s)).mp h.1,by simpa using h.2⟩)
    (fun c hm => ⟨hd c.facet (List.mem_map.mpr ⟨c,hm,rfl⟩),
      hn c.facet (List.mem_map.mpr ⟨c,hm,rfl⟩)⟩)
  have hseedSafe : ∀f, f∈MacroCircuitLift.facets env →
      f.DefinedAt (s*s) ∧ value (s*s) f.normal.z≠0 := by
    apply CyclicHistory.history_backward (fun f => f.DefinedAt (s*s) ∧ value (s*s) f.normal.z≠0)
      (fun r f h => ⟨(rotate_defined_iff r f (s*s)).mp h.1,by simpa using h.2⟩)
      (fun f b h => ⟨PointwiseStellarHistory.split_defined_parent (s*s) f b (fun g hg => (h g hg).1),
        MacroSeedSafety.split_parent_normal_nonzero (s*s) f b (fun g hg => (h g hg).1)⟩)
      _ _ _ ho
    intro f hf
    obtain ⟨c,hm,rfl⟩ := List.mem_map.mp hf
    exact hc c hm
  have hseed := macro_seed_good_from_safety s env hr (fun f hf => (hseedSafe f hf).1)
    (fun f hf => (hseedSafe f hf).2)
  have hdcs : ∀f, f∈cs.map Cell.facet → f.DefinedAt (s*s) := by
    intro f hf
    obtain ⟨c,hm,rfl⟩ := List.mem_map.mp hf
    exact (hc c hm).1
  have hg := CyclicHistory.history_pointwise s _ _ _ hseed ho hdcs
  have hout := reorder_forward cs hlen forward ReferenceEmission.turn
    (fun f => PointwiseStellarAlgebra.Good s (f.value (s*s)))
    (fun r f h => rotate_pointwise r f s h)
    (fun c hm => hg c.facet (List.mem_map.mpr ⟨c,hm,rfl⟩))
  intro f hf
  obtain ⟨c,hm,rfl⟩ := List.mem_map.mp hf
  exact hout c hm

theorem rooted_good_from_safety (s y : Rat) (a b p : E3) (g : Gradient) (gs : List Gradient)
    (ha : a.value (s*s)=root0.value (s*s)) (hb : b.value (s*s)=root1.value (s*s))
    (hp : p.value (s*s)=(flatRoot y).value (s*s))
    (hfirst : g.1/2+g.2*y=0) (hlast : (terminal g gs).1=0)
    (hd : ∀f, f∈rootedFan a b p g gs → f.DefinedAt (s*s))
    (hn : ∀f, f∈rootedFan a b p g gs → value (s*s) f.normal.z≠0) :
    ∀f, f∈rootedFan a b p g gs → PointwiseStellarAlgebra.Good s (f.value (s*s)) := by
  have hd' := rootedFan_defined_transfer (s*s) a b p (flatRoot y) g gs
    ⟨True.intro,True.intro,True.intro⟩ hd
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
  intro f hf
  have hm : f.value (s*s)∈(fan (flatRoot y) g gs).map (fun t => t.value (s*s)) := by
    rw [←hvalues]
    exact List.mem_map.mpr ⟨f,hf,rfl⟩
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hm
  rw [←he]
  exact hg t ht

/-- Full actual source/fixed reference emission with one computed certificate.
Its facet count is 1798+2N. This does not assert global convex support. -/
theorem actual_source_fixed_spatial_body (T L : Nat) (weights : List Nat) (relief : Nat → Rat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w) (hs : weights.sum=3*T) :
    ∃env : List Node, ∃last : State, ∃out : List EFacet, ∃cert : Certificate,
      run [] MacroCircuitData.program=some env ∧
      KeyedInterpreter.history (MacroStores.initial env weights.length)
        (fixedOperations weights.length relief)=some last ∧
      readFaces (macroOverlay last T L weights (initialBits T weights.length L))
        (fullLabels weights.length)=some out ∧
      out.length=1798+2*weights.length ∧ checkBody out=some cert ∧ SemanticBounds out cert ∧
      (∀v, (macroOverlay last T L weights (initialBits T weights.length L)).points v=none ↔
        ¬v<901+weights.length) ∧
      ∀s, InDomain cert.domain (s*s) → ∀f, f∈out →
        PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
        (physicalArea f).eval (s*s)=some (value (s*s) (physicalArea f)) ∧
        0<value (s*s) (physicalArea f) ∧ IsSpatialArea s f (value (s*s) (physicalArea f)) ∧
        ∀A, IsSpatialArea s f A → A=value (s*s) (physicalArea f) := by
  obtain ⟨env,hr,_,_⟩ := macro_execution
  obtain ⟨cs,last,hpaired,hkey,hl,hcyclic,_,hframe,_,_,_⟩ := fixed_keyed_association env weights.length relief
  have hlen : cs.length=1798 := by
    have h := congrArg List.length hl
    simpa only [List.length_map,final_face_count] using h
  let fixed := (referenceCells cs hlen).map Cell.facet
  let source := macroSourceFan env T L weights (initialBits T weights.length L)
  let out := splice fixed source
  have hfixedLen : fixed.length=1798 := by
    simp only [fixed,List.length_map,referenceCells,reorder_length]
  have hsourceLen : source.length=2*weights.length+1 := macroSourceFan_length _ _ _ _ _
  have hcount : out.length=1798+2*weights.length := by
    change (splice fixed source).length=1798+2*weights.length
    rw [splice_length fixed source hfixedLen (by omega),hsourceLen]
    omega
  have hread := splice_reads env T L weights (initialBits T weights.length L) relief cs last hlen hkey hl hframe hN
  have hfixedO := fixed_reference_oriented env relief cs hlen hr hcyclic
  have hsourceO := macroSourceFan_oriented env hr T L weights hN hT hw hs
  have horiented : ∀f, f∈out → Oriented f := by
    intro f hf
    rcases (splice_mem fixed source f).mp hf with hsource|hfixed
    · exact hsourceO f hsource
    · exact hfixedO f (List.mem_of_mem_drop hfixed)
  obtain ⟨cert,hcert⟩ := checkBody_complete out horiented
  refine ⟨env,last,out,cert,hr,hkey,hread,hcount,hcert,checkBody_sound out cert hcert,
    actual_full_point_domain env T L weights (initialBits T weights.length L) relief last hkey,?_⟩
  intro s hu
  have hd := body_defined out cert hcert (s*s) hu
  have hn := checked_normal_nonzero out cert hcert (s*s) hu
  have hsourceIn : ∀f, f∈source → f∈out := fun f hf => (splice_mem fixed source f).mpr (Or.inl hf)
  have hroot : fixed[0]?=some (rootFacet env) := by
    simp only [fixed,List.getElem?_map,referenceCells_root env weights.length relief cs last hlen hkey hl hframe,
      Option.map_some,rootCell]
  have hfixedSafety : ∀f, f∈fixed → f.DefinedAt (s*s) ∧ value (s*s) f.normal.z≠0 := by
    intro f hf
    rcases root_or_tail fixed (rootFacet env) hroot f hf with rfl|ht
    · exact root_safety env hr (s*s)
    · have hm := (splice_mem fixed source f).mpr (Or.inr ht)
      exact ⟨hd f hm,hn f hm⟩
  have hfixedGood := fixed_reference_good_from_safety s env relief cs hlen hr hcyclic
    (fun f hf => (hfixedSafety f hf).1) (fun f hf => (hfixedSafety f hf).2)
  have hv := macro_roots_value env hr (s*s)
  have hy := actual_heights_order T L weights hN hT (initialBits T weights.length L)
  have hsourceGood := rooted_good_from_safety s rootY _ _ _ _ _ hv.1 hv.2.1 hv.2.2.1
    (initial_boundary rootY _ hy) (terminal_x_zero (rootY,0) _)
    (fun f hf => hd f (hsourceIn f hf)) (fun f hf => hn f (hsourceIn f hf))
  have hgood : ∀f, f∈out → PointwiseStellarAlgebra.Good s (f.value (s*s)) := by
    intro f hf
    rcases (splice_mem fixed source f).mp hf with hsource|hfixed
    · exact hsourceGood f hsource
    · exact hfixedGood f (List.mem_of_mem_drop hfixed)
  exact literal_history_spatial_area s out [] out cert hgood rfl hcert hu

open Lean.Grind Std PointwiseAreaTransfer ConvexUnfolding.RationalTriangleTransfer
variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem actual_source_fixed_field_spatial_body (T L : Nat) (weights : List Nat) (relief : Nat → Rat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w) (hs : weights.sum=3*T) :
    ∃env : List Node, ∃last : State, ∃out : List EFacet, ∃cert : Certificate,
      run [] MacroCircuitData.program=some env ∧
      KeyedInterpreter.history (MacroStores.initial env weights.length)
        (fixedOperations weights.length relief)=some last ∧
      readFaces (macroOverlay last T L weights (initialBits T weights.length L))
        (fullLabels weights.length)=some out ∧
      out.length=1798+2*weights.length ∧ checkBody out=some cert ∧ SemanticBounds out cert ∧
      (∀v, (macroOverlay last T L weights (initialBits T weights.length L)).points v=none ↔
        ¬v<901+weights.length) ∧
      ∀s, InDomain cert.domain (s*s) → ∀f, f∈out →
        0<embed (K:=K) (value (s*s) (physicalArea f)) ∧
        IsFieldSpatialArea s f (embed (K:=K) (value (s*s) (physicalArea f))) ∧
        ∀A : K, IsFieldSpatialArea s f A → A=embed (value (s*s) (physicalArea f)) := by
  obtain ⟨env,last,out,cert,hr,hkey,hread,hlen,hc,hsem,hd,harea⟩ :=
    actual_source_fixed_spatial_body T L weights relief hN hT hw hs
  refine ⟨env,last,out,cert,hr,hkey,hread,hlen,hc,hsem,hd,?_⟩
  intro s hu f hf
  have h := harea s hu f hf
  exact spatial_area_transfer s f _ h.2.2.1 h.2.2.2.1

end ConvexUnfolding.SectionD.SourceAggregateCertificate
