module

public import ConvexUnfolding.Nets.Registered.CoreAssembly
public import ConvexUnfolding.Nets.Registered.SourceInterface
public import ConvexUnfolding.Nets.Heights.HeightW

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Revised core assembly (bounded piece specifications)

Module `ConvexUnfolding.Nets.Registered.CoreAssembly2`. The second-pass module
`ConvexUnfolding.Nets.Registered.CoreAssembly` is kept unchanged. Its hypotheses `LabelsSpec` and
`PointsValSpec`/`RecordsValSpec` are not jointly satisfiable with `PolyTime`: the label list of
a binary `N` is exponentially long, and an unbudgeted exact evaluator has no polynomial bound.
This module replaces them with:

* `LabelsSpecU labelsW`: input **unary** `N` (`List.replicate n true`). The core feeds
  `unaryClampW (pairWords N (budgetW 12 0 x))`, exact because `srcN x ≤ 12|x|` on valid words
  (from `construct_spec`: `1798+2N = |facets| ≤ 1798+24|x|`; `srcN_le`).
* `PointsValSpec'`, `RecordsValSpec'`: an explicit **budget word** `B` is the first input
  component. The meaning is required only when the squeeze and every register value have
  canonical size `ratSize ≤ |B|` (`NodesFit`).
* `EvalFit P cE dE H`: on valid words, the actual registers of `constructW`'s program fit the
  budget `budgetW cE dE (pairWords x 1^H)`. This is REG's obligation, to be discharged from
  `Con.SizeBoundsStatement`.

Proved: `srcN_le`, `coreWOf'_polyTime`, **`coreWOf_spec'`**, `bodyWWith'`, `bodyWWith'_polyTime`,
`bodyWWith'_meaning`, `reg_contract'`. These have the design notes types once the pieces are given.

Why the revised hypotheses are compatible with `PolyTime` (argued, not machine-checked):
* `LabelsSpecU` asks, for an input of length `n`, for `1798+2n` label triples with labels `< 901+n`
  (`fullLabels`); its output length is `O(n log n)`.
* `PointsValSpec'` and `RecordsValSpec'` constrain the output only when every value involved has
  size `≤ |B|`, and `B` is part of the input. A budgeted evaluator (`budgetedW`) is polynomial on
  every input and correct on fitting inputs.
* The REG2 specs `CpCvWSpec` and `VertexWSpec` constrain only inputs with `value nw = nOf o`, and
  `CircuitsRep` forces the circuit word to be at least as long as the facet list (`1798+2N` entries).
  So their outputs are polynomial in the input length.
* `CertWSpec` and `SqueezeWSpec` have binary outputs of the exact values. `SqueezeWSpec` is
  arithmetic on binary inputs (sums and maxima of linear terms).
* `CertWSpec` needs the certificate exponents to be computable within the budget implied by
  `Con.SizeBoundsStatement`. This is REG2's concern and is flagged in the design notes.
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

/-! ## Revised piece specifications -/

/-- Canonical binary size of a rational (sign-free): numerator and denominator digits. -/
def ratSize (q : Rat) : Nat := (natBits q.num.natAbs).length+(natBits q.den).length

/-- Registered `fullLabels` on a **unary** source count. -/
def LabelsSpecU (labelsW : W → W) : Prop :=
  ∀n : Nat, ∃lws, labelsW (List.replicate n true)=encodeList lws ∧
    ListRel LabelRep lws (SectionD.SourceReferenceSplice.fullLabels n)

/-- Every register value at `u` has canonical size at most `|B|`. -/
def NodesFit (B : W) (nodes : List Node) (u : Rat) : Prop :=
  ∀(i : Nat) (n : Node), nodes[i]?=some n →
    ratSize (SectionC.PointwiseEvaluation.value u n.expression)≤B.length

/-- Budgeted point evaluation: input `pairWords B (pairWords cw (pairWords sw (encodeList pws)))`. -/
def PointsValSpec' (pointsValW : W → W) : Prop :=
  ∀(B cw : W) nodes fs sw (s : Rat) (pws : List W) (es : List E3), CircuitsRep cw nodes fs →
    Represents sw s → ratSize s≤B.length → NodesFit B nodes (s*s) → ListRel (PointRep nodes) pws es →
      ∃vws, pointsValW (pairWords B (pairWords cw (pairWords sw (encodeList pws))))=encodeList vws ∧
        ListRel RepresentsPoint vws (es.map (physAt s))

/-- Budgeted record evaluation: input `pairWords B (pairWords cw (pairWords sw (encodeList lws)))`. -/
def RecordsValSpec' (recordsValW : W → W) : Prop :=
  ∀(B cw : W) nodes fs sw (s : Rat) (lws : List W) (qs : List SectionC.HistoryPlan.Labels),
    CircuitsRep cw nodes fs → Represents sw s → ratSize s≤B.length → NodesFit B nodes (s*s) →
    ListRel LabelRep lws qs →
      ∃rws, recordsValW (pairWords B (pairWords cw (pairWords sw (encodeList lws))))=encodeList rws ∧
        ListRel RepresentsFace rws ((qs.zip fs).map (Con.facetRecord s))

/-- The actual registers of `constructW`'s program fit the evaluation budget (REG obligation). -/
def EvalFit (constructW : W → W) (cE dE : Nat) (H : W → Nat) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀o, Con.reference H x=some o → ∀nodes : List Node,
    CircuitsRep (constructW (pairWords x (List.replicate (H x) true))) nodes o.facets →
    ratSize (Con.squeezeOf (Con.schedule H x).k)≤cE*(pairWords x (List.replicate (H x) true)).length+dE ∧
    ∀(i : Nat) (n : Node), nodes[i]?=some n →
      ratSize (SectionC.PointwiseEvaluation.value
        (Con.squeezeOf (Con.schedule H x).k*Con.squeezeOf (Con.schedule H x).k) n.expression)≤
        cE*(pairWords x (List.replicate (H x) true)).length+dE

/-- All revised piece specifications at height `H`. -/
def CorePieces.AllSpecs' (P : CorePieces) (H : W → Nat) : Prop :=
  NTSpec P.ntW ∧ ConstructSpec P.constructW H ∧ LabelsSpecU P.labelsW ∧ PointsValSpec' P.pointsValW ∧
    RecordsValSpec' P.recordsValW ∧ CertWSpec P.certW ∧ CpCvWSpec P.cpcvW ∧ SqueezeWSpec P.sqW ∧
    VertexWSpec P.vertW ∧ SortWSpec P.sortW

/-! ## The revised core program -/

namespace CorePieces

variable (P : CorePieces) (cB dB cE dE : Nat)

/-- Unary `N`, clamped at `12·|x|`. -/
def unaryN (a : W) : W := unaryClampW (pairWords (P.nW a) (budgetW 12 0 (firstWord a)))
def verts' (a : W) : W :=
  P.pointsValW (pairWords (budgetW cE dE a) (pairWords (P.cwW a) (pairWords (P.sW cB dB a)
    (P.vertW (pairWords (P.nW a) (P.cwW a))))))
def faces' (a : W) : W :=
  P.sortW (P.recordsValW (pairWords (budgetW cE dE a) (pairWords (P.cwW a) (pairWords (P.sW cB dB a)
    (P.labelsW (P.unaryN a))))))

end CorePieces

/-- **The revised registered core program**. -/
def coreWOf' (P : CorePieces) (cB dB cE dE : Nat) (a : W) : W :=
  pairWords (P.verts' cB dB cE dE a) (P.faces' cB dB cE dE a)

theorem coreWOf'_polyTime (P : CorePieces) (cB dB cE dE : Nat) (h : P.AllPolyTime) :
    PolyTime (coreWOf' P cB dB cE dE) := by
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
  have hb : PolyTime (budgetW cE dE) := budgetW_polyTime cE dE
  have hun : PolyTime P.unaryN :=
    polyTime_comp (g:=unaryClampW) unaryClampW_polyTime (pw _ _ hn
      (polyTime_comp (g:=budgetW 12 0) (budgetW_polyTime 12 0) firstWord_polyTime))
  have hv : PolyTime (P.verts' cB dB cE dE) :=
    polyTime_comp (g:=P.pointsValW) hpts (pw _ _ hb (pw _ _ hcw (pw _ _ hs
      (polyTime_comp (g:=P.vertW) hvert (pw _ _ hn hcw)))))
  have hf : PolyTime (P.faces' cB dB cE dE) :=
    polyTime_comp (g:=P.sortW) hsort (polyTime_comp (g:=P.recordsValW) hrec (pw _ _ hb (pw _ _ hcw
      (pw _ _ hs (polyTime_comp (g:=P.labelsW) hlab hun)))))
  exact pw _ _ hv hf

/-- `srcN x ≤ 12·|x|` on valid words. -/
theorem srcN_le {x : W} {src : BinarySource.Source} (hx : BinarySource.parse x=some src) :
    srcN x≤12*x.length := by
  obtain ⟨p,_,_,_,_,_,_,_,hflen,hfle,_⟩ := Con.construct_spec x src hx 0 0
  omega

/-- **`CoreSpec` of the revised core program**, from the revised piece specifications. -/
theorem coreWOf_spec' (P : CorePieces) (cB dB cE dE : Nat) (H : W → Nat) (hs : P.AllSpecs' H)
    (hk : KBound cB dB H) (hfit : EvalFit P.constructW cE dE H) : CoreSpec (coreWOf' P cB dB cE dE) H := by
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
  have hfit' := hfit x src hx p ho
  generalize ha : pairWords x (List.replicate (H x) true)=a
  rw [ha] at hfit'
  have hfa : firstWord a=x := by rw [← ha, firstWord_pair]
  have hsa : secondWord a=List.replicate (H x) true := by rw [← ha, secondWord_pair]
  -- N, T
  obtain ⟨nw,tw,hntx,hnv,htv⟩ := hnt x src hx
  have hN : P.nW a=nw := by simp [CorePieces.nW,hfa,hntx]
  have hT : P.tW a=tw := by simp [CorePieces.tW,hfa,hntx]
  -- circuits
  obtain ⟨nodes,hcw⟩ := hcon x src hx p ho
  rw [ha] at hcw
  obtain ⟨hfs,hfn⟩ := hfit' nodes hcw
  have hBl : (budgetW cE dE a).length=cE*a.length+dE := by simp [budgetW_spec]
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
  obtain ⟨vws,hvv,hvrel⟩ := hpts (budgetW cE dE a) _ nodes _ _ _ pws _ hcw hsw (by rw [hBl]; exact hfs)
    (fun i n h => by rw [hBl]; exact hfn i n h) hes
  have hverts : P.verts' cB dB cE dE a=encodeList vws := by
    simp only [CorePieces.verts',hN,hcwa,hvw]; exact hvv
  -- faces
  have hun : P.unaryN a=List.replicate (srcN x) true := by
    have hm : min (srcN x) (12*x.length+0)=srcN x := Nat.min_eq_left (by have := srcN_le hx; omega)
    rw [CorePieces.unaryN,hN,hfa,unaryClampW_spec,budgetW_spec,List.length_replicate,hnv,hm]
  obtain ⟨lws,hlw,hlrel⟩ := hlab (srcN x)
  obtain ⟨rws,hrw,hrrel⟩ := hrec (budgetW cE dE a) _ nodes _ _ _ lws _ hcw hsw (by rw [hBl]; exact hfs)
    (fun i n h => by rw [hBl]; exact hfn i n h) hlrel
  rw [← hlabels] at hrrel
  obtain ⟨ws',hsw',hsrel⟩ := hsort rws _ hrrel
  have hfaces : P.faces' cB dB cE dE a=encodeList ws' := by
    simp only [CorePieces.faces',hun,hcwa,hlw,hrw,hsw']
  rw [hbody]
  refine ⟨vws,ws',?_,?_,?_⟩
  · simp only [coreWOf',hverts,hfaces]
  · have e : ((List.range (Con.vertexCount p)).map (Con.vertexE3 p)).map
        (physAt (Con.squeezeOf (Con.schedule H x).k))=
        (List.range (Con.vertexCount p)).map (Con.physicalPoint p (Con.squeezeOf (Con.schedule H x).k)) := by
      rw [List.map_map]; rfl
    show ListRel RepresentsPoint vws
      ((List.range (Con.vertexCount p)).map (Con.physicalPoint p (Con.squeezeOf (Con.schedule H x).k)))
    rw [← e]; exact hvrel
  · simpa [Con.physicalBodyAt,Con.records] using hsrel


/-! ## The revised constructor at HGT's height -/

/-- The registered constructor (revised assembly). -/
def bodyWWith' (P : CorePieces) (cB dB cE dE : Nat) : W → W :=
  bodyWOf 528 1413866 Ext.heightW (coreWOf' P cB dB cE dE)

theorem bodyWWith'_polyTime (P : CorePieces) (cB dB cE dE : Nat) (h : P.AllPolyTime) :
    PolyTime (bodyWWith' P cB dB cE dE) :=
  bodyWOf_polyTime _ _ _ _ Ext.heightW_polyTime (coreWOf'_polyTime P cB dB cE dE h)

theorem bodyWWith'_meaning (P : CorePieces) (cB dB cE dE : Nat) (hs : P.AllSpecs' Ext.coeffHeight)
    (hk : KBound cB dB Ext.coeffHeight) (hfit : EvalFit P.constructW cE dE Ext.coeffHeight) :
    BodyMeaning (bodyWWith' P cB dB cE dE) encodeData (Con.bodyData Ext.coeffHeight) :=
  bodyW_meaning_con 528 1413866 Ext.heightW (coreWOf' P cB dB cE dE) Ext.coeffHeight
    (fun x _ _ => Ext.heightW_value_all x) (fun x _ _ => Ext.coeffHeight_le_linear x)
    (coreWOf_spec' P cB dB cE dE Ext.coeffHeight hs hk hfit)

/-- **REG's three obligations of `Interface.reduction_from_contract`** (revised assembly). -/
theorem reg_contract' (P : CorePieces) (cB dB cE dE : Nat) (hp : P.AllPolyTime)
    (hs : P.AllSpecs' Ext.coeffHeight) (hk : KBound cB dB Ext.coeffHeight)
    (hfit : EvalFit P.constructW cE dE Ext.coeffHeight) :
    PolyTime (bodyWWith' P cB dB cE dE) ∧ EncodeSpec encodeData ∧
      BodyMeaning (bodyWWith' P cB dB cE dE) encodeData (Con.bodyData Ext.coeffHeight) :=
  ⟨bodyWWith'_polyTime P cB dB cE dE hp,encodeData_spec,bodyWWith'_meaning P cB dB cE dE hs hk hfit⟩

end ConvexUnfolding.SectionI.Reg
