module

public import ConvexUnfolding.Nets.Body.Coverage
public import ConvexUnfolding.Polyhedron.Generator.DictionaryAlgebra
public import ConvexUnfolding.Polyhedron.AnnotatedFiniteFamily

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Module `ConvexUnfolding.Nets.Body.Spec`, namespace `ConvexUnfolding.SectionI.Con`.

Proved (every valid source word, every `H`, every compression `L` and parameter `xi`):

* `construct_spec` / `reference_spec` / `preliminary_spec`: the reference construction succeeds
  and its output is literally the assembly at S's relief rule, with
  `o.compiled = compileSource src`, `nOf o = srcN x`, `o.compiled.target = srcT x`, the keyed history,
  `readFaces (pointStore o L) (facetLabels o) = some o.facets`, `1798 + 2N` facets, the certificate
  `checkBody o.facets = some o.certificate` with `SemanticBounds`, the store domain `v < 901 + N`,
  and `vertexExpr o v = (pointStore o L).points v` for every `v < 901 + N`;
* `source_link`, `relief_source_link`: the source-side target `Ts` of the construction (the
  `c.target` fed to `macroOverlay`/`initialBits`) and the Theorem A box target `T` of the relief are
  the same number `srcT x` (Python: `construct_reference(weights, target, …)` uses one `target`
  for the baselines/ε and for `insert_sources`); with positivity, `sum w = 3 T`, `N ≥ 1`;
* `schedule_k`: the squeeze power is `squeezePower (withDefaults N T H A A0 Cv (some Cp))`;
* `physicalBody_spec`: `physicalBody H x = physicalBodyAt o k`; its vertices are the `901+N` points
  `(x_v(s²), y_v(s²), s·h_v(s²))` read from the keyed point store, `s = 2^-k`; its faces are a
  permutation of the records `(sortLabel q, 2·value (s²) (physicalArea f))` over
  `(fullLabels N).zip o.facets`, sorted lexicographically, `1798 + 2N` of them; `InDomain A0 (s²)`;
* `physical_area_pos`: every record area is positive (from `compiled_assembly_spatial`);
* `physical_near_reference`: every coordinate of every vertex at `t = s²` is within
  `2^A t²` of `refPoint` (from `checkBody_sound`).

The global classification is open.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionC.ExprSafety ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.LiteralBodyCertificate ConvexUnfolding.SectionC.KeyedInterpreter
open ConvexUnfolding.SectionC.AnalyticCircuit ConvexUnfolding.SectionC.AnnotatedFiniteFamily
open ConvexUnfolding.SectionC.LiteralStellarHistory
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength reliefExponent compressionBits squeezePower
  withDefaults)
open ConvexUnfolding.SectionI.Interface (W srcN srcT PhysicalBody)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output construct compiled_assembly_spatial)

/-- The keyed point store of an output at compression `L` (the store read by `construct`). -/
def pointStore (o : Output) (L : Nat) : State :=
  SourceOverlay.macroOverlay o.fixedState o.compiled.target L o.compiled.weights
    (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length L)

/-! ## Reading faces -/

theorem readFaces_zip (st : State) : ∀ (ls : List HistoryPlan.Labels) (fs : List EFacet),
    readFaces st ls=some fs → ls.length=fs.length ∧ ∀ p, p∈ls.zip fs → readFacet st p.1=some p.2
  | [], fs, h => by
    simp only [readFaces,Option.some.injEq] at h
    subst h
    exact ⟨rfl,fun p hp => by simp at hp⟩
  | q::ls, fs, h => by
    simp only [readFaces] at h
    cases h1 : readFacet st q with
    | none => simp [h1] at h
    | some f =>
      cases h2 : readFaces st ls with
      | none => simp [h1,h2] at h
      | some gs =>
        simp [h1,h2] at h
        subst h
        obtain ⟨hl,hz⟩ := readFaces_zip st ls gs h2
        refine ⟨by simp [hl],?_⟩
        intro p hp
        simp only [List.zip_cons_cons,List.mem_cons] at hp
        rcases hp with rfl|hp
        · exact h1
        · exact hz p hp

theorem cornerOf_store (st : State) (q : HistoryPlan.Labels) (f : EFacet) (v : Nat) (e : E3)
    (hr : readFacet st q=some f) (hc : cornerOf v q f=some e) : st.points v=some e := by
  obtain ⟨h0,h1,h2,_⟩ := (DictionaryAlgebra.readFacet_some st q f).mp hr
  unfold cornerOf at hc
  by_cases a : q.1=v
  · rw [ite_eq_left_of_eq_true _ _ (eq_true a)] at hc; cases hc; rw [←a]; exact h0
  · rw [ite_eq_right_of_eq_false _ _ (eq_false a)] at hc
    by_cases b : q.2.1=v
    · rw [ite_eq_left_of_eq_true _ _ (eq_true b)] at hc; cases hc; rw [←b]; exact h1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false b)] at hc
      by_cases c : q.2.2=v
      · rw [ite_eq_left_of_eq_true _ _ (eq_true c)] at hc; cases hc; rw [←c]; exact h2
      · rw [ite_eq_right_of_eq_false _ _ (eq_false c)] at hc; cases hc

theorem cornerOf_isSome (q : HistoryPlan.Labels) (f : EFacet) (v : Nat)
    (h : q.1=v ∨ q.2.1=v ∨ q.2.2=v) : ∃ e, cornerOf v q f=some e := by
  unfold cornerOf
  by_cases a : q.1=v
  · exact ⟨_,ite_eq_left_of_eq_true _ _ (eq_true a)⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false a)]
    by_cases b : q.2.1=v
    · exact ⟨_,ite_eq_left_of_eq_true _ _ (eq_true b)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false b)]
      have c : q.2.2=v := by omega
      exact ⟨_,ite_eq_left_of_eq_true _ _ (eq_true c)⟩

theorem cornerOf_corner (q : HistoryPlan.Labels) (f : EFacet) (v : Nat) (e : E3)
    (h : cornerOf v q f=some e) : e=f.p0 ∨ e=f.p1 ∨ e=f.p2 := by
  unfold cornerOf at h
  by_cases a : q.1=v
  · rw [ite_eq_left_of_eq_true _ _ (eq_true a)] at h; cases h; exact Or.inl rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false a)] at h
    by_cases b : q.2.1=v
    · rw [ite_eq_left_of_eq_true _ _ (eq_true b)] at h; cases h; exact Or.inr (Or.inl rfl)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false b)] at h
      by_cases c : q.2.2=v
      · rw [ite_eq_left_of_eq_true _ _ (eq_true c)] at h; cases h; exact Or.inr (Or.inr rfl)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false c)] at h; cases h

/-- The vertex expression of every actual label is the keyed point store entry. -/
theorem vertexExpr_store (o : Output) (st : State)
    (hread : readFaces st (facetLabels o)=some o.facets) (v : Nat) (hv : v<vertexCount o) :
    vertexExpr o v=st.points v := by
  obtain ⟨hl,hz⟩ := readFaces_zip st _ _ hread
  have hall : ∀ e, vertexExpr o v=some e → st.points v=some e := by
    intro e he
    obtain ⟨p,hp,hc⟩ := List.exists_of_findSome?_eq_some he
    exact cornerOf_store st p.1 p.2 v e (hz p hp) hc
  obtain ⟨q,hq,hc⟩ := fullLabels_cover (nOf o) v hv
  have hq' : q∈facetLabels o := hq
  obtain ⟨i,hi,hqi⟩ := List.mem_iff_getElem.mp hq'
  have hi2 : i<o.facets.length := by omega
  have hi' : i<((facetLabels o).zip o.facets).length := by simp only [List.length_zip]; omega
  have hpm := List.getElem_mem hi'
  rw [List.getElem_zip] at hpm
  cases h : vertexExpr o v with
  | some e => exact (hall e h).symm
  | none =>
    exfalso
    unfold vertexExpr at h
    have hn := List.findSome?_eq_none_iff.mp h _ hpm
    simp only [hqi] at hn
    obtain ⟨e,he⟩ := cornerOf_isSome q (o.facets[i]'hi2) v hc
    rw [hn] at he
    cases he

theorem vertexE3_of_store (o : Output) (st : State)
    (hread : readFaces st (facetLabels o)=some o.facets) (v : Nat) (p : E3)
    (hp : st.points v=some p) (hv : v<vertexCount o) : vertexE3 o v=p := by
  simp [vertexE3,vertexExpr_store o st hread v hv,hp]

/-! ## The construction on valid words -/

theorem compile_of_parse {x : W} {src : BinarySource.Source} (hx : BinarySource.parse x=some src) :
    BinarySource.compile x=some (BinarySource.compileSource src) := by
  simp [BinarySource.compile,hx]

/-- The reference construction at any `L`, `xi` on a valid word, in full. -/
theorem construct_spec (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (L : Nat) (xi : Rat) :
    ∃ o : Output, Interface.referenceOf relief x L xi=some o ∧
      o.compiled=BinarySource.compileSource src ∧ nOf o=srcN x ∧ o.compiled.target=srcT x ∧
      CircuitProgram.run [] MacroCircuitData.program=some o.environment ∧
      KeyedInterpreter.history (MacroStores.initial o.environment (srcN x))
        (FixedAssociation.fixedOperations (srcN x) (relief (srcN x) (srcT x) xi))=some o.fixedState ∧
      readFaces (pointStore o L) (facetLabels o)=some o.facets ∧
      o.facets.length=1798+2*srcN x ∧ o.facets.length≤1798+24*x.length ∧
      checkBody o.facets=some o.certificate ∧ SemanticBounds o.facets o.certificate ∧
      (∀ v, (pointStore o L).points v=none ↔ ¬v<vertexCount o) ∧
      (∀ v, v<vertexCount o → vertexExpr o v=(pointStore o L).points v) ∧
      ∀ s, InDomain o.certificate.domain (s*s) → ∀ f, f∈o.facets →
        PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
        (physicalArea f).eval (s*s)=some (PointwiseEvaluation.value (s*s) (physicalArea f)) ∧
        0<PointwiseEvaluation.value (s*s) (physicalArea f) ∧
        PointwiseSpatialArea.IsSpatialArea s f (PointwiseEvaluation.value (s*s) (physicalArea f)) ∧
        ∀ A, PointwiseSpatialArea.IsSpatialArea s f A → A=PointwiseEvaluation.value (s*s) (physicalArea f) := by
  have hc := compile_of_parse hx
  have hN := Interface.srcN_of_parse hx
  have hT := Interface.srcT_of_parse hx
  have hlen := (BinarySource.compiled_contract x _ hc).2.1
  obtain ⟨o,ho,hoc,henv,hkey,hread,hcount,hbound,hcert,hsem,hdom,harea⟩ :=
    compiled_assembly_spatial x L (relief (srcN x) (srcT x) xi) _ hc
  rw [←hoc] at hkey hread hcount hdom hlen
  have hn : nOf o=srcN x := by unfold nOf; rw [hN,hlen,hoc]
  have hwl : o.compiled.weights.length=srcN x := hn
  have hdom' : ∀ v, (pointStore o L).points v=none ↔ ¬v<vertexCount o := by
    intro v; unfold vertexCount nOf; exact hdom v
  have hread' : readFaces (pointStore o L) (facetLabels o)=some o.facets := by
    unfold facetLabels pointStore nOf; exact hread
  refine ⟨o,ho,hoc,hn,by rw [hoc,hT],henv,?_,hread',?_,hbound,hcert,hsem,hdom',
    fun v hv => vertexExpr_store o _ hread' v hv,harea⟩
  · rw [hwl] at hkey; exact hkey
  · rw [hcount,hwl]

theorem reference_spec (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) :
    ∃ o : Output, reference H x=some o ∧
      o.compiled=BinarySource.compileSource src ∧ nOf o=srcN x ∧ o.compiled.target=srcT x ∧
      readFaces (pointStore o (compressionBits (H x))) (facetLabels o)=some o.facets ∧
      checkBody o.facets=some o.certificate ∧ SemanticBounds o.facets o.certificate :=
  by
  obtain ⟨o,h1,h2,h3,h4,_,_,h7,_,_,h10,h11,_⟩ := construct_spec x src hx (compressionBits (H x))
    (1/power (reliefExponent (H x)))
  exact ⟨o,h1,h2,h3,h4,h7,h10,h11⟩

theorem preliminary_isSome (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
    ∃ o : Output, preliminary x=some o ∧ o.compiled=BinarySource.compileSource src := by
  obtain ⟨o,h1,h2,_⟩ := construct_spec x src hx 0 0
  exact ⟨o,h1,h2⟩

/-- Any successful construction output on a valid word is the one of `construct_spec`. -/
theorem output_unique (x : W) (L : Nat) (xi : Rat) (o o' : Output)
    (h : Interface.referenceOf relief x L xi=some o) (h' : Interface.referenceOf relief x L xi=some o') :
    o=o' := Option.some.inj (h.symm.trans h')

/-! ## Source target `Ts` and box target `T` -/

/-- The source-side data of the construction (`Ts = o.compiled.target`, the weights) are those of
the word, and `Ts = srcT x` is also the target of the relief rule (box target `T`). -/
theorem source_link (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (L : Nat) (xi : Rat) (o : Output) (h : Interface.referenceOf relief x L xi=some o) :
    o.compiled=BinarySource.compileSource src ∧ o.compiled.target=srcT x ∧
      o.compiled.weights.length=srcN x ∧ o.compiled.weights=Interface.srcWeights x ∧
      0<o.compiled.weights.length ∧ (∀ w, w∈o.compiled.weights → 0<w) ∧
      o.compiled.weights.sum=3*o.compiled.target ∧ 0<o.compiled.target ∧ 1≤(srcT x : Rat) := by
  obtain ⟨p,hp,hpc,hpn,hpt,_⟩ := construct_spec x src hx L xi
  have e := output_unique x L xi o p h hp
  subst e
  obtain ⟨h5,_,hw,hs,hT,_⟩ := BinarySource.compiled_contract x _ (compile_of_parse hx)
  refine ⟨hpc,hpt,hpn,?_,?_,?_,?_,?_,?_⟩
  · rw [hpc]; exact (Interface.srcWeights_of_parse hx).symm
  · show 0<nOf o
    rw [hpn,Interface.srcN_of_parse hx]; omega
  · rw [hpc]; exact hw
  · rw [hpc]; exact hs
  · rw [hpc]; exact hT
  · rw [←hpt,hpc]; exact_mod_cast Nat.succ_le_of_lt hT

/-- The relief used by the construction is the Theorem A box relief at `T = Ts = srcT x`. -/
theorem relief_source_link (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (L : Nat) (xi : Rat) (o : Output) (h : Interface.referenceOf relief x L xi=some o) :
    relief (srcN x) (srcT x) xi=
      SectionH.FixedSupport.boxRelief (1/((o.compiled.target : Nat) : Rat))
        (boxPoint (srcN x) (srcT x)).1 (boxPoint (srcN x) (srcT x)).2.1
        (boxPoint (srcN x) (srcT x)).2.2.1 (boxPoint (srcN x) (srcT x)).2.2.2 xi := by
  rw [(source_link x src hx L xi o h).2.1]
  exact relief_box _ _ _

/-! ## Schedule and physical body -/

theorem schedule_k (H : W → Nat) (x : W) (o : Output) (hr : reference H x=some o) :
    (schedule H x).k=squeezePower (withDefaults (srcN x) (srcT x) (H x) o.certificate.error
      o.certificate.domain (Cv o) (some (Cp o))) := by
  unfold schedule scheduleWith
  dsimp only
  unfold reference at hr
  rw [hr]

theorem physical_domain (H : W → Nat) (x : W) (o : Output) (hr : reference H x=some o) :
    InDomain o.certificate.domain (squeezeOf (schedule H x).k*squeezeOf (schedule H x).k) := by
  rw [schedule_k H x o hr]
  exact schedule_domain _

theorem physicalBody_of_reference (H : W → Nat) (x : W) (o : Output) (hr : reference H x=some o) :
    physicalBody H x=physicalBodyAt o (schedule H x).k := by
  unfold physicalBody
  rw [hr]

theorem labelLE_trans (a b c : BinaryTarget.FacetLabel) (h1 : labelLE a b=true) (h2 : labelLE b c=true) :
    labelLE a c=true := by
  simp only [labelLE,decide_eq_true_eq] at h1 h2 ⊢
  omega

theorem labelLE_total (a b : BinaryTarget.FacetLabel) : (labelLE a b || labelLE b a)=true := by
  simp only [labelLE,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem records_sorted (l : List (BinaryTarget.FacetLabel × Rat)) :
    (l.mergeSort recordLE).Pairwise (fun r t => recordLE r t=true) :=
  List.pairwise_mergeSort (fun a b c h1 h2 => labelLE_trans a.1 b.1 c.1 h1 h2)
    (fun a b => labelLE_total a.1 b.1) l

/-- **Specification of the physical body** (Python `physical_body`) on every valid word. -/
theorem physicalBody_spec (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (hr : reference H x=some o) :
    (schedule H x).k=squeezePower (withDefaults (srcN x) (srcT x) (H x) o.certificate.error
        o.certificate.domain (Cv o) (some (Cp o))) ∧
    physicalBody H x=physicalBodyAt o (schedule H x).k ∧
    (physicalBody H x).vertices.length=901+srcN x ∧
    (∀ v p, (pointStore o (compressionBits (H x))).points v=some p →
      (physicalBody H x).vertices.getD v ⟨0,0,0⟩=
        ⟨PointwiseEvaluation.value (squeezeOf (schedule H x).k*squeezeOf (schedule H x).k) p.x,
         PointwiseEvaluation.value (squeezeOf (schedule H x).k*squeezeOf (schedule H x).k) p.y,
         squeezeOf (schedule H x).k*
           PointwiseEvaluation.value (squeezeOf (schedule H x).k*squeezeOf (schedule H x).k) p.z⟩) ∧
    (∀ v, (pointStore o (compressionBits (H x))).points v=none ↔ ¬v<901+srcN x) ∧
    (physicalBody H x).faces.Perm
      (((facetLabels o).zip o.facets).map (facetRecord (squeezeOf (schedule H x).k))) ∧
    (physicalBody H x).faces.Pairwise (fun r t => recordLE r t=true) ∧
    (physicalBody H x).faces.length=1798+2*srcN x ∧
    facetLabels o=SectionD.SourceReferenceSplice.fullLabels (srcN x) ∧
    InDomain o.certificate.domain (squeezeOf (schedule H x).k*squeezeOf (schedule H x).k) := by
  obtain ⟨p,hp,_,hn,_,_,_,hread,hcount,_,_,_,hdom,_,_⟩ :=
    construct_spec x src hx (compressionBits (H x)) (1/power (reliefExponent (H x)))
  have e := output_unique _ _ _ o p hr hp
  subst e
  have hb := physicalBody_of_reference H x o hr
  have hvc : vertexCount o=901+srcN x := by unfold vertexCount; rw [hn]
  refine ⟨schedule_k H x o hr,hb,?_,?_,?_,?_,?_,?_,?_,physical_domain H x o hr⟩
  · rw [hb]; simp [physicalBodyAt,hvc]
  · intro v q hq
    have hv : v<vertexCount o := by
      by_cases hc : v<vertexCount o
      · exact hc
      · rw [(hdom v).mpr hc] at hq; cases hq
    rw [hb]
    simp only [physicalBodyAt]
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hv]
    simp only [Option.map_some,Option.getD_some,physicalPoint]
    rw [vertexE3_of_store o _ hread v q hq hv]
  · intro v; rw [hdom v,hvc]
  · rw [hb]; exact List.mergeSort_perm _ _
  · rw [hb]; exact records_sorted _
  · rw [hb]
    simp only [physicalBodyAt,List.length_mergeSort,records,List.length_map,List.length_zip]
    have hl := (readFaces_zip _ _ _ hread).1
    have h1 : (facetLabels o).length=1798+2*srcN x := by
      unfold facetLabels; rw [hn,SectionD.SourceReferenceSplice.fullLabels_length]
    omega
  · unfold facetLabels; rw [hn]

theorem mem_records (o : Output) (s : Rat) (r : BinaryTarget.FacetLabel × Rat)
    (h : r∈records o s) : ∃ q f, (q,f)∈(facetLabels o).zip o.facets ∧ f∈o.facets ∧
      r=(sortLabel q,2*PointwiseEvaluation.value (s*s) (physicalArea f)) := by
  obtain ⟨⟨q,f⟩,hm,rfl⟩ := List.mem_map.mp h
  exact ⟨q,f,hm,(List.of_mem_zip hm).2,rfl⟩

/-- Every facet record of the physical body has positive doubled area. -/
theorem physical_area_pos (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (hr : reference H x=some o) :
    ∀ r, r∈(physicalBody H x).faces → 0<r.2 := by
  obtain ⟨p,hp,_,_,_,_,_,_,_,_,_,_,_,_,harea⟩ :=
    construct_spec x src hx (compressionBits (H x)) (1/power (reliefExponent (H x)))
  have e := output_unique _ _ _ o p hr hp
  subst e
  intro r hm
  rw [physicalBody_of_reference H x o hr] at hm
  simp only [physicalBodyAt,List.mem_mergeSort] at hm
  obtain ⟨q,f,_,hf,rfl⟩ := mem_records o _ r hm
  have hpos := (harea _ (physical_domain H x o hr) f hf).2.2.1
  show 0<2*_
  have h2 : (0:Rat)<2 := by decide
  exact Rat.mul_pos h2 hpos

theorem coordinate_of_corner (fs : List EFacet) (f : EFacet) (hf : f∈fs) (e : E3)
    (he : e=f.p0 ∨ e=f.p1 ∨ e=f.p2) :
    coordinateRecord e.x∈coordinates fs ∧ coordinateRecord e.y∈coordinates fs ∧
      coordinateRecord e.z∈coordinates fs := by
  unfold coordinates
  rcases he with rfl|rfl|rfl <;>
    exact ⟨List.mem_flatMap.mpr ⟨f,hf,by simp [pointCoordinates]⟩,
      List.mem_flatMap.mpr ⟨f,hf,by simp [pointCoordinates]⟩,
      List.mem_flatMap.mpr ⟨f,hf,by simp [pointCoordinates]⟩⟩

theorem bounded_of_coordinate (fs : List EFacet) (cert : Certificate) (hs : SemanticBounds fs cert)
    (u : Rat) (hu : InDomain cert.domain u) (e : DividedDifference.Expr) (he : coordinateRecord e∈coordinates fs) :
    e.eval u=some (PointwiseEvaluation.value u e) ∧
      Bounded (PointwiseEvaluation.value u e-(totalJet e).value) (power cert.error*u*u) := by
  obtain ⟨w,hw,hb⟩ := (hs u hu).1 _ he
  have hv := (PointwiseEvaluation.eval_defined u e w hw).2
  rw [hv]
  exact ⟨hw,hb⟩

/-- Every coordinate of every vertex at `t` in the certificate domain is within `2^A t²` of
the reference point (the unscaled height; the physical height is `s` times it). -/
theorem vertex_near_reference (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (L : Nat) (xi : Rat) (o : Output) (h : Interface.referenceOf relief x L xi=some o)
    (t : Rat) (ht : InDomain o.certificate.domain t) (v : Nat) (hv : v<vertexCount o) :
    Bounded (PointwiseEvaluation.value t (vertexE3 o v).x-(refPoint o v).x) (power o.certificate.error*t*t) ∧
    Bounded (PointwiseEvaluation.value t (vertexE3 o v).y-(refPoint o v).y) (power o.certificate.error*t*t) ∧
    Bounded (PointwiseEvaluation.value t (vertexE3 o v).z-(refPoint o v).z) (power o.certificate.error*t*t) := by
  obtain ⟨p,hp,_,_,_,_,_,hread,_,_,_,hsem,hdom,hstore,_⟩ := construct_spec x src hx L xi
  have e := output_unique _ _ _ o p h hp
  subst e
  have hsome : ∃ q, vertexExpr o v=some q := by
    rw [hstore v hv]
    cases hq : (pointStore o L).points v with
    | some q => exact ⟨q,rfl⟩
    | none => exact absurd hv ((hdom v).mp hq)
  obtain ⟨q,hq⟩ := hsome
  obtain ⟨⟨lab,f⟩,hm,hc⟩ := List.exists_of_findSome?_eq_some hq
  have hf := (List.of_mem_zip hm).2
  have hcor := coordinate_of_corner o.facets f hf q (cornerOf_corner lab f v q hc)
  have hE : vertexE3 o v=q := by simp [vertexE3,hq]
  simp only [refPoint,hE]
  exact ⟨(bounded_of_coordinate _ _ hsem t ht _ hcor.1).2,(bounded_of_coordinate _ _ hsem t ht _ hcor.2.1).2,
    (bounded_of_coordinate _ _ hsem t ht _ hcor.2.2).2⟩

/-- `physical_near_reference`: the physical body's coordinates at the scheduled squeeze. -/
theorem physical_near_reference (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (hr : reference H x=some o)
    (v : Nat) (hv : v<vertexCount o) :
    let t := squeezeOf (schedule H x).k*squeezeOf (schedule H x).k
    Bounded (PointwiseEvaluation.value t (vertexE3 o v).x-(refPoint o v).x) (power o.certificate.error*t*t) ∧
    Bounded (PointwiseEvaluation.value t (vertexE3 o v).y-(refPoint o v).y) (power o.certificate.error*t*t) ∧
    Bounded (PointwiseEvaluation.value t (vertexE3 o v).z-(refPoint o v).z) (power o.certificate.error*t*t) :=
  vertex_near_reference x src hx _ _ o hr _ (physical_domain H x o hr) v hv

end ConvexUnfolding.SectionI.Con
