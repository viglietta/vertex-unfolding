module

public import ConvexUnfolding.Nets.Registered.CoreInterface

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Assembly of the registered core program `coreW` and its `CoreSpec`

Module `ConvexUnfolding.Nets.Registered.CoreAssembly`.

`coreWOf` assembles the core program from its pieces, every piece an explicit argument:

* REG pieces (items (a), (b) and the evaluator; specs here): `ntW` (binary `N = srcN x`,
  `T = srcT x`, spec `NTSpec`), `constructW` (circuit-body word of `Con.reference H x`, spec
  `ConstructSpec`), `labelsW` (registered `fullLabels`, spec `LabelsSpec`), `pointsValW`
  (evaluation of register triples at the squeeze, spec `PointsValSpec`), `recordsValW`
  (sorted-label face records at the squeeze, spec `RecordsValSpec`);
* REG2 pieces: `certW`, `cpcvW`,
  `sqW` (squeeze power), `vertW`, `sortW`;
* the clamp constants `cB dB` for the unary squeeze power, with hypothesis `KBound`.

Proved:
* `lenW_value : value (lenW w) = w.length` (registered unary-to-binary), `lenW_polyTime`;
* `coreWOf_polyTime`: `PolyTime` of all pieces ⇒ `PolyTime (coreWOf …)` (all inputs);
* **`coreWOf_spec`**: the piece specifications and `KBound` ⇒ `CoreSpec (coreWOf …) H`, i.e. on
  every valid word the core output represents CON's frozen `Con.physicalBody H x`. The proof
  uses only CON's `construct_spec` and `physicalBody_spec`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents RepresentsPoint)
open ConvexUnfolding.SectionC.ExprSafety (E3)
open ConvexUnfolding.SectionC.CircuitProgram (Node)

/-! ## Helpers -/

theorem ListRel.of_getElem {α β : Type} {R : α → β → Prop} :
    ∀(as : List α) (bs : List β), as.length=bs.length →
      (∀i (h1 : i<as.length) (h2 : i<bs.length), R (as[i]'h1) (bs[i]'h2)) → ListRel R as bs := by
  intro as
  induction as with
  | nil => intro bs h _; cases bs with
    | nil => exact ListRel.nil
    | cons _ _ => simp at h
  | cons a as ih =>
    intro bs h hR
    cases bs with
    | nil => simp at h
    | cons b bs =>
      refine ListRel.cons (hR 0 (by simp) (by simp)) (ih bs (by simpa using h) ?_)
      intro i h1 h2
      exact hR (i+1) (by simp; omega) (by simp; omega)

/-- Binary length of a word: `value (lenW w) = w.length`. -/
def lenW (w : W) : W := iterateWith succW (constWord []) (fun w => w) w

theorem iter_succW_value : ∀(k : Nat) (a : W), value (iter succW k a)=value a+k := by
  intro k
  induction k with
  | zero => intro a; simp
  | succ k ih => intro a; rw [iter_succ,ih,succW_value]; omega

theorem lenW_value (w : W) : value (lenW w)=w.length := by
  simp [lenW,iterateWith,constWord,iter_succW_value,value]

theorem lenW_polyTime : PolyTime lenW :=
  iterateWith_polyTime _ _ _ (iterateWord_polyTime_of_additive _ succW_polyTime 2 succW_length)
    (constWord_polyTime []) polyTime_id

/-! ## Specifications of the REG pieces -/

/-- `ntW x = pairWords N T` with `N = srcN x`, `T = srcT x` on valid words (item (a)). -/
def NTSpec (ntW : W → W) : Prop :=
  ∀x src, BinarySource.parse x=some src →
    ∃nw tw, ntW x=pairWords nw tw ∧ value nw=srcN x ∧ value tw=srcT x

/-- Registered `construct` at the scheduled compression and parameter (item (b)). -/
def ConstructSpec (constructW : W → W) (H : W → Nat) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀o, Con.reference H x=some o →
    ∃nodes, CircuitsRep (constructW (pairWords x (List.replicate (H x) true))) nodes o.facets

/-- A label triple word `pairWords a (pairWords b c)`. -/
def LabelRep (w : W) (q : SectionC.HistoryPlan.Labels) : Prop :=
  ∃a b c, w=pairWords a (pairWords b c) ∧ value a=q.1 ∧ value b=q.2.1 ∧ value c=q.2.2

/-- Registered `SourceReferenceSplice.fullLabels` (item (b)). -/
def LabelsSpec (labelsW : W → W) : Prop :=
  ∀nw : W, ∃lws, labelsW nw=encodeList lws ∧
    ListRel LabelRep lws (SectionD.SourceReferenceSplice.fullLabels (value nw))

/-- Physical point of an `E3` at squeeze `s`. -/
def physAt (s : Rat) (e : E3) : RationalArea.Q3 :=
  ⟨SectionC.PointwiseEvaluation.value (s*s) e.x,SectionC.PointwiseEvaluation.value (s*s) e.y,
    s*SectionC.PointwiseEvaluation.value (s*s) e.z⟩

/-- Evaluation of point words (register triples) at the squeeze (REG evaluator). -/
def PointsValSpec (pointsValW : W → W) : Prop :=
  ∀cw nodes fs sw (s : Rat) (pws : List W) (es : List E3), CircuitsRep cw nodes fs → Represents sw s →
    ListRel (PointRep nodes) pws es →
      ∃vws, pointsValW (pairWords cw (pairWords sw (encodeList pws)))=encodeList vws ∧
        ListRel RepresentsPoint vws (es.map (physAt s))

/-- Face records `(sortLabel q, 2·area)` at the squeeze, in facet order (REG evaluator with
REG2's `sortLabelW`). -/
def RecordsValSpec (recordsValW : W → W) : Prop :=
  ∀cw nodes fs sw (s : Rat) (lws : List W) (qs : List SectionC.HistoryPlan.Labels),
    CircuitsRep cw nodes fs → Represents sw s → ListRel LabelRep lws qs →
      ∃rws, recordsValW (pairWords cw (pairWords sw (encodeList lws)))=encodeList rws ∧
        ListRel RepresentsFace rws ((qs.zip fs).map (Con.facetRecord s))

/-- The clamp of the unary squeeze power does not bite on valid words. -/
def KBound (cB dB : Nat) (H : W → Nat) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀o, Con.reference H x=some o →
    SectionB.FiniteSchedule.squeezePower (SectionB.FiniteSchedule.withDefaults (srcN x) (srcT x) (H x)
      o.certificate.error o.certificate.domain (Con.Cv o) (some (Con.Cp o)))≤
      cB*(pairWords x (List.replicate (H x) true)).length+dB

/-! ## The core program -/

/-- The pieces of the core program, as one record of word functions (data only). -/
structure CorePieces where
  ntW : W → W
  constructW : W → W
  labelsW : W → W
  pointsValW : W → W
  recordsValW : W → W
  certW : W → W
  cpcvW : W → W
  sqW : W → W
  vertW : W → W
  sortW : W → W

namespace CorePieces

variable (P : CorePieces) (cB dB : Nat)

def nW (a : W) : W := firstWord (P.ntW (firstWord a))
def tW (a : W) : W := secondWord (P.ntW (firstWord a))
def cwW (a : W) : W := P.constructW a
def aW (a : W) : W := firstWord (P.certW (P.cwW a))
def a0W (a : W) : W := secondWord (P.certW (P.cwW a))
def cpW (a : W) : W := firstWord (P.cpcvW (pairWords (P.nW a) (P.cwW a)))
def cvW (a : W) : W := secondWord (P.cpcvW (pairWords (P.nW a) (P.cwW a)))
def kW (a : W) : W :=
  P.sqW (pairWords (P.nW a) (pairWords (P.tW a) (pairWords (lenW (secondWord a))
    (pairWords (P.aW a) (pairWords (P.a0W a) (pairWords (P.cvW a) (P.cpW a)))))))
def kU (a : W) : W := unaryClampW (pairWords (P.kW a) (budgetW cB dB a))
def sW (a : W) : W := squeezeW (P.kU cB dB a)
def verts (a : W) : W :=
  P.pointsValW (pairWords (P.cwW a) (pairWords (P.sW cB dB a) (P.vertW (pairWords (P.nW a) (P.cwW a)))))
def faces (a : W) : W :=
  P.sortW (P.recordsValW (pairWords (P.cwW a) (pairWords (P.sW cB dB a) (P.labelsW (P.nW a)))))

end CorePieces

/-- **The registered core program**: input `pairWords x (1^H)`, output the body word. -/
def coreWOf (P : CorePieces) (cB dB : Nat) (a : W) : W := pairWords (P.verts cB dB a) (P.faces cB dB a)

/-- All pieces are polynomial time. -/
def CorePieces.AllPolyTime (P : CorePieces) : Prop :=
  PolyTime P.ntW ∧ PolyTime P.constructW ∧ PolyTime P.labelsW ∧ PolyTime P.pointsValW ∧
    PolyTime P.recordsValW ∧ PolyTime P.certW ∧ PolyTime P.cpcvW ∧ PolyTime P.sqW ∧
    PolyTime P.vertW ∧ PolyTime P.sortW

/-- All piece specifications at height `H`. -/
def CorePieces.AllSpecs (P : CorePieces) (H : W → Nat) : Prop :=
  NTSpec P.ntW ∧ ConstructSpec P.constructW H ∧ LabelsSpec P.labelsW ∧ PointsValSpec P.pointsValW ∧
    RecordsValSpec P.recordsValW ∧ CertWSpec P.certW ∧ CpCvWSpec P.cpcvW ∧ SqueezeWSpec P.sqW ∧
    VertexWSpec P.vertW ∧ SortWSpec P.sortW

theorem coreWOf_polyTime (P : CorePieces) (cB dB : Nat) (h : P.AllPolyTime) :
    PolyTime (coreWOf P cB dB) := by
  obtain ⟨hnt,hcon,hlab,hpts,hrec,hcert,hcpcv,hsq,hvert,hsort⟩ := h
  have pw := fun (f g : W → W) (hf : PolyTime f) (hg : PolyTime g) => pairWith_polyTime f g hf hg
  have hn : PolyTime P.nW :=
    polyTime_comp (g:=firstWord) firstWord_polyTime (polyTime_comp (g:=P.ntW) hnt firstWord_polyTime)
  have ht : PolyTime P.tW :=
    polyTime_comp (g:=secondWord) secondWord_polyTime (polyTime_comp (g:=P.ntW) hnt firstWord_polyTime)
  have hcw : PolyTime P.cwW := hcon
  have ha : PolyTime P.aW :=
    polyTime_comp (g:=firstWord) firstWord_polyTime (polyTime_comp (g:=P.certW) hcert hcw)
  have ha0 : PolyTime P.a0W :=
    polyTime_comp (g:=secondWord) secondWord_polyTime (polyTime_comp (g:=P.certW) hcert hcw)
  have hcc : PolyTime (fun a => P.cpcvW (pairWords (P.nW a) (P.cwW a))) :=
    polyTime_comp (g:=P.cpcvW) hcpcv (pw _ _ hn hcw)
  have hcp : PolyTime P.cpW := polyTime_comp (g:=firstWord) firstWord_polyTime hcc
  have hcv : PolyTime P.cvW := polyTime_comp (g:=secondWord) secondWord_polyTime hcc
  have hh : PolyTime (fun a => lenW (secondWord a)) :=
    polyTime_comp (g:=lenW) lenW_polyTime secondWord_polyTime
  have hk : PolyTime P.kW :=
    polyTime_comp (g:=P.sqW) hsq (pw _ _ hn (pw _ _ ht (pw _ _ hh (pw _ _ ha (pw _ _ ha0 (pw _ _ hcv hcp))))))
  have hku : PolyTime (P.kU cB dB) :=
    polyTime_comp (g:=unaryClampW) unaryClampW_polyTime (pw _ _ hk (budgetW_polyTime cB dB))
  have hs : PolyTime (P.sW cB dB) := polyTime_comp (g:=squeezeW) squeezeW_polyTime hku
  have hv : PolyTime (P.verts cB dB) :=
    polyTime_comp (g:=P.pointsValW) hpts (pw _ _ hcw (pw _ _ hs
      (polyTime_comp (g:=P.vertW) hvert (pw _ _ hn hcw))))
  have hf : PolyTime (P.faces cB dB) :=
    polyTime_comp (g:=P.sortW) hsort (polyTime_comp (g:=P.recordsValW) hrec (pw _ _ hcw (pw _ _ hs
      (polyTime_comp (g:=P.labelsW) hlab hn))))
  exact pw _ _ hv hf

/-! ## The core specification -/

theorem reference_some (H : W → Nat) {x : W} {src : BinarySource.Source}
    (hx : BinarySource.parse x=some src) : ∃o, Con.reference H x=some o := by
  obtain ⟨o,ho,_⟩ := Con.construct_spec x src hx (SectionB.FiniteSchedule.compressionBits (H x))
    (1/SectionC.DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x)))
  exact ⟨o,ho⟩

/-- **`CoreSpec` of the assembled core program**, from the piece specifications. -/
theorem coreWOf_spec (P : CorePieces) (cB dB : Nat) (H : W → Nat) (hs : P.AllSpecs H)
    (hk : KBound cB dB H) : CoreSpec (coreWOf P cB dB) H := by
  obtain ⟨hnt,hcon,hlab,hpts,hrec,hcert,hcpcv,hsq,hvert,hsort⟩ := hs
  intro x src hx
  obtain ⟨o,ho⟩ := reference_some H hx
  -- CON facts about o
  obtain ⟨p,hp,_,hn,_,_,_,_,hflen,_,hcheck,_,hdom,hstore,_⟩ :=
    Con.construct_spec x src hx (SectionB.FiniteSchedule.compressionBits (H x))
      (1/SectionC.DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x)))
  have e : p=o := Con.output_unique _ _ _ p o hp ho
  subst e
  obtain ⟨hkeq,hbody,_,_,_,_,_,_,hlabels,_⟩ := Con.physicalBody_spec H x src hx p ho
  -- the input word
  generalize ha : pairWords x (List.replicate (H x) true)=a
  have hfa : firstWord a=x := by rw [← ha, firstWord_pair]
  have hsa : secondWord a=List.replicate (H x) true := by rw [← ha, secondWord_pair]
  -- N, T
  obtain ⟨nw,tw,hntx,hnv,htv⟩ := hnt x src hx
  have hN : P.nW a=nw := by simp [CorePieces.nW,hfa,hntx]
  have hT : P.tW a=tw := by simp [CorePieces.tW,hfa,hntx]
  -- circuits
  obtain ⟨nodes,hcw⟩ := hcon x src hx p ho
  rw [ha] at hcw
  have hcwa : P.cwW a=P.constructW a := rfl
  -- certificate
  obtain ⟨aw,a0w,hcer,hav,ha0v⟩ := hcert _ nodes _ p.certificate hcw hcheck
  have hA : P.aW a=aw := by simp [CorePieces.aW,hcwa,hcer]
  have hA0 : P.a0W a=a0w := by simp [CorePieces.a0W,hcwa,hcer]
  -- Cp, Cv
  have hnv' : value nw=Con.nOf p := by rw [hnv,hn]
  obtain ⟨cpw,cvw,hcc,hcpv,hcvv⟩ := hcpcv p nw _ nodes hnv' hcw
  have hCp : P.cpW a=cpw := by simp [CorePieces.cpW,hN,hcwa,hcc]
  have hCv : P.cvW a=cvw := by simp [CorePieces.cvW,hN,hcwa,hcc]
  -- squeeze power
  have hkv : value (P.kW a)=(Con.schedule H x).k := by
    rw [hkeq]
    simp only [CorePieces.kW,hN,hT,hA,hA0,hCp,hCv,hsa]
    rw [hsq]
    simp only [lenW_value,List.length_replicate,hnv,htv,hav,ha0v,hcpv,hcvv]
  have hkb := hk x src hx p ho
  rw [ha,← hkeq] at hkb
  have hkU : P.kU cB dB a=List.replicate (Con.schedule H x).k true := by
    have hm : min (Con.schedule H x).k (cB*a.length+dB)=(Con.schedule H x).k := Nat.min_eq_left hkb
    rw [CorePieces.kU,unaryClampW_spec,budgetW_spec,List.length_replicate,hkv,hm]
  have hsw : Represents (P.sW cB dB a) (Con.squeezeOf (Con.schedule H x).k) := by
    show Represents (squeezeW (P.kU cB dB a)) _
    rw [hkU]
    simpa using squeezeW_represents (List.replicate (Con.schedule H x).k true)
  -- vertices
  obtain ⟨pws,hvw,hplen,hpr⟩ := hvert p nw _ nodes hnv' hcw
  have hes : ListRel (PointRep nodes) pws ((List.range (Con.vertexCount p)).map (Con.vertexE3 p)) := by
    apply ListRel.of_getElem
    · simp [hplen]
    · intro i h1 h2
      have hi : i<Con.vertexCount p := by rw [← hplen]; exact h1
      have hsome : ∃q, Con.vertexExpr p i=some q := by
        rw [hstore i hi]
        cases hq : (Con.pointStore p (SectionB.FiniteSchedule.compressionBits (H x))).points i with
        | some q => exact ⟨q,rfl⟩
        | none => exact absurd hi ((hdom i).mp hq)
      obtain ⟨q,hq⟩ := hsome
      have : ((List.range (Con.vertexCount p)).map (Con.vertexE3 p))[i]'h2=q := by
        simp [Con.vertexE3,hq]
      rw [this]
      exact hpr i h1 q hq
  obtain ⟨vws,hvv,hvrel⟩ := hpts _ nodes _ _ _ pws _ hcw hsw hes
  have hverts : P.verts cB dB a=encodeList vws := by
    simp only [CorePieces.verts,hN,hcwa,hvw]; exact hvv
  -- faces
  obtain ⟨lws,hlw,hlrel⟩ := hlab nw
  obtain ⟨rws,hrw,hrrel⟩ := hrec _ nodes _ _ _ lws _ hcw hsw hlrel
  have hq : SectionD.SourceReferenceSplice.fullLabels (value nw)=Con.facetLabels p := by
    rw [hnv,hlabels]
  rw [hq] at hrrel
  obtain ⟨ws',hsw',hsrel⟩ := hsort rws _ hrrel
  have hfaces : P.faces cB dB a=encodeList ws' := by
    simp only [CorePieces.faces,hN,hcwa,hlw,hrw,hsw']
  rw [hbody]
  refine ⟨vws,ws',?_,?_,?_⟩
  · simp only [coreWOf,hverts,hfaces]
  · have e : ((List.range (Con.vertexCount p)).map (Con.vertexE3 p)).map
        (physAt (Con.squeezeOf (Con.schedule H x).k))=
        (List.range (Con.vertexCount p)).map (Con.physicalPoint p (Con.squeezeOf (Con.schedule H x).k)) := by
      rw [List.map_map]; rfl
    show ListRel RepresentsPoint vws
      ((List.range (Con.vertexCount p)).map (Con.physicalPoint p (Con.squeezeOf (Con.schedule H x).k)))
    rw [← e]; exact hvrel
  · simpa [Con.physicalBodyAt,Con.records] using hsrel

end ConvexUnfolding.SectionI.Reg
