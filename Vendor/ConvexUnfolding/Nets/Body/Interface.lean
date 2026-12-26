module

public import ConvexUnfolding.Nets.Assembly.ReductionFromGeometry
public import ConvexUnfolding.Nets.Exterior.ExteriorCount
public import ConvexUnfolding.Nets.FixedSupport.FixedSupportStrict
public import ConvexUnfolding.Polyhedron.Source.BinarySourceAssembly
public import ConvexUnfolding.Polyhedron.FiniteSchedule
public import ConvexUnfolding.Input.GeometricDataValidity

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Module `ConvexUnfolding.Nets.Body.Interface`.

This module fixes the shared *data* types, the *Prop-valued specifications* that
each component must prove about the functions it owns, and one assembly
theorem, `reduction_from_contract`, which shows that the specifications together
give `MultiplicativePolyReduction BinarySource.count BinaryTarget.count` through the
unchanged theorem `Reduction.Geometry.reduction_from_geometry`.

What is defined here (genuine definitions, no stubs):

* the source view `srcN`, `srcT`, `srcWeights` of a word (defaults `0`/`[]` on
  malformed words), the exterior layout `layoutOf x = ExteriorCount.layout (srcN x)`
  and the constant `Kext = 2697`;
* `meshOf d`, the mesh of target data `d` read off the unchanged `meshFromData`;
* `ratCode q`, the canonical CUN rational code of a Lean rational, with
  `ratCode_canonical`; `pointCode`, `PhysicalBody` and `PhysicalBody.data`;
* `Schedule`, the record of the numerical schedule parameters, and
  `scheduleInputs`;
* `referenceOf`, the data-only reference constructor at a given
  compression and active-guard parameter, for any relief rule.

What is specified here:
`DataCanonical`, `EncodeSpec`, `BodyMeaning`, `TheoremVSpec`, `ReliefSpec`, `BoxRule`,
`ScheduleRule`, `ExtDecodes`, `CanonicalSpec` (Theorem B), `CheckSpec`, `UaSpec`,
`H2aSpec`, `H2bSpec`, `UbSpec`.

What is proved here: `ratCode_canonical`, `srcN_of_parse`, `hParse_of_contract`
and `reduction_from_contract` (the reduction from the specifications), and its
classification corollary. Nothing here proves any geometric statement; every
specification is an explicit hypothesis of `reduction_from_contract`. -/

@[expose] public section
namespace ConvexUnfolding.SectionI.Interface

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.MachineCounting ConvexUnfolding.CountingBridge
open ConvexUnfolding.CountingSimplePadding
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionH.Reduction.Geometry
open ConvexUnfolding.SectionH.CountingExterior

/-- Binary words of the registered framework. -/
abbrev W := Complexity.Word

/-! ## 1. The source view of a word -/

/-- Number of sources `N = 3r` of a valid word; `0` on malformed words. -/
def srcN (x : W) : Nat :=
  match BinarySource.parse x with
  | some src => ExteriorCount.nSrc src
  | none => 0

/-- Padded target `T` of a valid word; `0` on malformed words. -/
def srcT (x : W) : Nat :=
  match BinarySource.parse x with
  | some src => (BinarySource.compileSource src).target
  | none => 0

/-- Padded weights `w_0..w_{N-1}` of a valid word; `[]` on malformed words. -/
def srcWeights (x : W) : List Nat :=
  match BinarySource.parse x with
  | some src => (BinarySource.compileSource src).weights
  | none => []

theorem srcN_of_parse {x : W} {src : BinarySource.Source} (h : BinarySource.parse x=some src) :
    srcN x=3*(BinarySource.compileSource src).triples := by
  simp [srcN,h,ExteriorCount.nSrc]

theorem srcT_of_parse {x : W} {src : BinarySource.Source} (h : BinarySource.parse x=some src) :
    srcT x=(BinarySource.compileSource src).target := by
  simp [srcT,h]

theorem srcWeights_of_parse {x : W} {src : BinarySource.Source} (h : BinarySource.parse x=some src) :
    srcWeights x=(BinarySource.compileSource src).weights := by
  simp [srcWeights,h]

/-- The exterior layout of the word: the concrete layout with `N = srcN x`. -/
def layoutOf (x : W) : Layout := ExteriorCount.layout (srcN x)

/-- The constant number of exterior labels. -/
def Kext : Nat := 2697

/-! ## 2. Target data -/

/-- The labelled mesh of target data, read off the unchanged `meshFromData`
(the empty mesh when `meshFromData` fails). -/
def meshOf (d : BinaryTarget.Data) : MaskAdapter.Mesh :=
  (BinaryTarget.meshFromData d).getD ⟨[],[]⟩

/-- Canonical CUN code of a rational (Python `rat_bits`). -/
def ratCode (q : Rat) : BinaryTarget.RationalCode :=
  ⟨decide (q.num<0),q.num.natAbs,q.den-1⟩

theorem ratCode_canonical (q : Rat) : (ratCode q).Canonical := by
  unfold ratCode BinaryTarget.RationalCode.Canonical
  have hd : q.den-1+1=q.den := Nat.sub_add_cancel (Nat.pos_of_ne_zero q.den_nz)
  refine ⟨?_,?_⟩
  · simp only [hd]
    exact q.reduced
  · intro h
    simp only at h
    have : q.num=0 := Int.natAbs_eq_zero.mp h
    simp [this]

/-- Canonical vertex code of a rational point. -/
def pointCode (p : RationalArea.Q3) : BinaryTarget.VertexCode :=
  ⟨ratCode p.x,ratCode p.y,ratCode p.z⟩

/-- Every rational field of the record is canonical (needed for `parse ∘ encode = id`). -/
def DataCanonical (d : BinaryTarget.Data) : Prop :=
  (∀v, v∈d.vertices → v.x.Canonical ∧ v.y.Canonical ∧ v.z.Canonical) ∧
    ∀f, f∈d.faces → f.area.Canonical

/-- The physical body as Lean rationals: vertices in constructor label order, and
facet records `(sorted label triple, doubled area)` in lexicographic order
(Python `physical_body`). -/
structure PhysicalBody where
  vertices : List RationalArea.Q3
  faces : List (BinaryTarget.FacetLabel × Rat)

/-- The CUN record of a physical body (Python `Body.data`). -/
def PhysicalBody.data (b : PhysicalBody) : BinaryTarget.Data :=
  ⟨b.vertices.map pointCode,b.faces.map (fun p => ⟨p.1.a,p.1.b,p.1.c,ratCode p.2⟩)⟩

theorem PhysicalBody.data_canonical (b : PhysicalBody) : DataCanonical b.data := by
  refine ⟨?_,?_⟩
  · intro v hv
    simp only [PhysicalBody.data,List.mem_map] at hv
    obtain ⟨p,_,rfl⟩ := hv
    exact ⟨ratCode_canonical _,ratCode_canonical _,ratCode_canonical _⟩
  · intro f hf
    simp only [PhysicalBody.data,List.mem_map] at hf
    obtain ⟨p,_,rfl⟩ := hf
    exact ratCode_canonical _

/-! ## 3. Reference, relief and schedule -/

/-- The Theorem A relief box at target `T` and active-guard parameter `xi`, with the constants `f_i = glob.f_in / glob.f_id`. -/
def InTheoremABox (T : Nat) (relief : Nat → Rat) (xi : Rat) : Prop :=
  ∃t0 t1 t2 eps : Rat, SectionH.FixedSupport.InReliefBox
    ((SectionH.FixedSupport.Cert.glob.f0n:Rat)/SectionH.FixedSupport.Cert.glob.f0d)
    ((SectionH.FixedSupport.Cert.glob.f1n:Rat)/SectionH.FixedSupport.Cert.glob.f1d)
    ((SectionH.FixedSupport.Cert.glob.f2n:Rat)/SectionH.FixedSupport.Cert.glob.f2d)
    relief (T:Rat) t0 t1 t2 eps xi

/-- Spec of the relief rule `relief N T xi`: on every valid word
and every `0 ≤ xi ≤ 1` the per-birth relief lies in the Theorem A box. -/
def ReliefSpec (relief : Nat → Nat → Rat → Nat → Rat) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀xi : Rat, 0≤xi → xi≤1 →
    InTheoremABox (srcT x) (relief (srcN x) (srcT x) xi) xi

/-- The relief rule is the Theorem A box relief at a box point `(t0,t1,t2,ε)` that
depends only on `(N,T)` (Python: baseline reliefs from `floor_sqrt`, `ρ_U = 2^-768/T`,
`ε = 2^-100000/((N+1)^4 T^4)`), and on `ξ` only through `boxRelief`. Owned by CON. -/
def BoxRule (relief : Nat → Nat → Rat → Nat → Rat) (boxPoint : Nat → Nat → Rat × Rat × Rat × Rat) :
    Prop :=
  ∀N T : Nat, ∀xi : Rat, relief N T xi=
    SectionH.FixedSupport.boxRelief (1/(T:Rat)) (boxPoint N T).1 (boxPoint N T).2.1
      (boxPoint N T).2.2.1 (boxPoint N T).2.2.2 xi

/-- The data-only reference constructor (Python `construct_reference`)
at compression bits `L` and active-guard parameter `xi`, for a relief rule. -/
def referenceOf (relief : Nat → Nat → Rat → Nat → Rat) (x : W) (L : Nat) (xi : Rat) :
    Option SectionD.BinarySourceAssembly.Output :=
  SectionD.BinarySourceAssembly.construct x L (relief (srcN x) (srcT x) xi)

/-- The numerical schedule of one instance (Python `reduce_word` steps 3–6). -/
structure Schedule where
  /-- coefficient height `H ≥ 1` (pass 1) -/
  H : Nat
  /-- compression bits `L = J + 64` -/
  L : Nat
  /-- active-guard parameter `ξ = 2^-b`, `b = 2H+12` -/
  xi : Rat
  /-- coordinate error power `A` (certificate) -/
  A : Nat
  /-- domain power `A0` (certificate) -/
  A0 : Nat
  /-- projected coordinate bits `C_p` of the reference -/
  Cp : Nat
  /-- `C_v = max(C_p, unsqueezed height bits)` -/
  Cv : Nat
  /-- final squeeze power `k`; `s = 2^-k`, `t = s^2` -/
  k : Nat
  deriving Repr

/-- The schedule inputs of a word for given schedule data. -/
def scheduleInputs (x : W) (s : Schedule) : SectionB.FiniteSchedule.Inputs :=
  SectionB.FiniteSchedule.withDefaults (srcN x) (srcT x) s.H s.A s.A0 s.Cv (some s.Cp)

/-- The arithmetic rules linking the schedule fields (Python `source_parameters`,
`coordinate_certificate`, `build_schedule`), given the certificate of the reference
family. The values of `H`, `Cp`, `Cv` are fixed by their owners' definitions. -/
def ScheduleRule (x : W) (cert : SectionC.LiteralBodyCertificate.Certificate) (s : Schedule) : Prop :=
  1≤s.H ∧ s.L=SectionB.FiniteSchedule.compressionBits s.H ∧
    s.xi=1/SectionC.DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent s.H) ∧
    s.A=cert.error ∧ s.A0=cert.domain ∧ s.Cp≤s.Cv ∧
    s.k=SectionB.FiniteSchedule.squeezePower (scheduleInputs x s)

/-! ## 4. Constructor, encoder and Theorem V -/

/-- Spec of the encoder: `parse` reads back every canonical record. -/
def EncodeSpec (enc : BinaryTarget.Data → W) : Prop :=
  ∀d, DataCanonical d → BinaryTarget.parse (enc d)=some d

/-- Meaning of the registered constructor `bodyW`: on valid words
it outputs the encoding of the functional body record. -/
def BodyMeaning (bodyW : W → W) (enc : BinaryTarget.Data → W) (bodyData : W → BinaryTarget.Data) :
    Prop :=
  ∀x src, BinarySource.parse x=some src → bodyW x=enc (bodyData x)

/-- **Theorem V** in Lean form: on every valid word the body record is
canonical, `meshFromData` succeeds on it, and the mesh has `2697 + 3N` edges. -/
def TheoremVSpec (bodyData : W → BinaryTarget.Data) : Prop :=
  ∀x src, BinarySource.parse x=some src →
    DataCanonical (bodyData x) ∧ (BinaryTarget.meshFromData (bodyData x)).isSome=true ∧
      (meshOf (bodyData x)).edges.length=Kext+3*srcN x

/-! ## 5. Exterior acceptance and the per-instance hypotheses -/

/-- Accepted exterior words are decoded states. -/
def ExtDecodes (extW : W → W) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e : W, extAccOf extW x e=true →
    ExteriorDecode.decode (srcN x) e=true

/-- **Theorem B**: some exterior word of length `2697` is accepted. -/
def CanonicalSpec (extW : W → W) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∃e0 : W, e0.length=Kext ∧ extAccOf extW x e0=true

/-- `hCheck` of `reduction_from_geometry` for `L = layoutOf`, `K = 2697`. -/
def CheckSpec (mesh : W → MaskAdapter.Mesh) (geo : W → W → Bool) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(mesh x).edges.length →
    (MaskAdapter.check (mesh x) m=true ↔
      FullTree (3*(BinarySource.compileSource src).triples) (layoutOf x).nQ Kext (layoutOf x).extEnds
        (extPart Kext (layoutOf x).extPos m) (srcOf src (layoutOf x) m) ∧ geo x m=true)

/-- `hUa` of `reduction_from_geometry`. -/
def UaSpec (mesh : W → MaskAdapter.Mesh) (extW : W → W) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(mesh x).edges.length →
    MaskAdapter.check (mesh x) m=true → extAccOf extW x (extPart Kext (layoutOf x).extPos m)=true

/-- `hH2a` of `reduction_from_geometry`. -/
def H2aSpec (mesh : W → MaskAdapter.Mesh) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(mesh x).edges.length →
    MaskAdapter.check (mesh x) m=true → ∀o,
    IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o →
    SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==0))≤
      (BinarySource.compileSource src).target ∧
    SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==1))≤
      2*(BinarySource.compileSource src).target ∧
    ∀i, i<3*(BinarySource.compileSource src).triples → o.getD i 0≠2

/-- `hH2b` of `reduction_from_geometry`. -/
def H2bSpec (mesh : W → MaskAdapter.Mesh) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(mesh x).edges.length →
    MaskAdapter.check (mesh x) m=true → ∀ss : List Bool,
    ss.length=(BinarySource.compileSource src).triples →
    IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m)
      (CountingPadding.owners (liftBits ss)) →
    ∀t, t<(BinarySource.compileSource src).triples →
      ((srcOf src (layoutOf x) m).drop (9*t)).take 9≠badBlock (ss.getD t false)

/-- `hUb` of `reduction_from_geometry`. -/
def UbSpec (mesh : W → MaskAdapter.Mesh) (extW : W → W) (geo : W → W → Bool) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∀e σ β : W, extAccOf extW x e=true →
    σ.length=3*(BinarySource.compileSource src).triples →
    SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
    β.length=(BinarySource.compileSource src).triples →
    geo x (glue (mesh x).edges.length (layoutOf x).posLabel e (srcWord (recover σ) β))=true

/-! ## 6. Assembly -/

/-- `hParse` from the encoder spec, the constructor meaning and Theorem V. -/
theorem hParse_of_contract (bodyW : W → W) (enc : BinaryTarget.Data → W)
    (bodyData : W → BinaryTarget.Data)
    (hEnc : EncodeSpec enc) (hMean : BodyMeaning bodyW enc bodyData) (hV : TheoremVSpec bodyData) :
    ∀x src, BinarySource.parse x=some src →
      BinaryTarget.parseMesh (bodyW x)=some (meshOf (bodyData x)) := by
  intro x src h
  obtain ⟨hc,hs,_⟩ := hV x src h
  rw [hMean x src h]
  unfold BinaryTarget.parseMesh
  rw [hEnc _ hc]
  cases hm : BinaryTarget.meshFromData (bodyData x) with
  | none => rw [hm] at hs; simp at hs
  | some m => simp [meshOf,hm]

/-- **The reduction from the contract.** If the components deliver

* `bodyW` with `PolyTime bodyW`, an encoder `enc`, a functional body record `bodyData`
  with `EncodeSpec enc`, `BodyMeaning bodyW enc bodyData`, `TheoremVSpec bodyData`;
* `extW` with `PolyTime extW` and `ExtDecodes extW`, and `CanonicalSpec extW` (Theorem B);
* a non-overlap predicate `geo` with `CheckSpec`, `UaSpec`, `H2aSpec`, `H2bSpec`, `UbSpec`
  for `mesh = meshOf ∘ bodyData`,

then `MultiplicativePolyReduction BinarySource.count BinaryTarget.count` holds (through the
unchanged `reduction_from_geometry` with `K = 2697`, `L = layoutOf`). -/
theorem reduction_from_contract (bodyW : W → W) (enc : BinaryTarget.Data → W)
    (bodyData : W → BinaryTarget.Data) (extW : W → W) (geo : W → W → Bool)
    (hbody : PolyTime bodyW) (hext : PolyTime extW)
    (hEnc : EncodeSpec enc) (hMean : BodyMeaning bodyW enc bodyData) (hV : TheoremVSpec bodyData)
    (hDec : ExtDecodes extW) (hB : CanonicalSpec extW)
    (hCheck : CheckSpec (fun x => meshOf (bodyData x)) geo)
    (hUa : UaSpec (fun x => meshOf (bodyData x)) extW)
    (hH2a : H2aSpec (fun x => meshOf (bodyData x)))
    (hH2b : H2bSpec (fun x => meshOf (bodyData x)))
    (hUb : UbSpec (fun x => meshOf (bodyData x)) extW geo) :
    MultiplicativePolyReduction BinarySource.count BinaryTarget.count := by
  refine reduction_from_geometry bodyW extW Kext (fun x => meshOf (bodyData x)) layoutOf geo
    hbody hext (hParse_of_contract bodyW enc bodyData hEnc hMean hV) hB ?_ ?_ hCheck ?_ hUa hH2a hH2b hUb
  · intro x src h
    have hN : 1≤3*(BinarySource.compileSource src).triples := ExteriorCount.nSrc_pos x src h
    have e := srcN_of_parse h
    simp only [layoutOf,ExteriorCount.layout,Kext,e]
    exact ExteriorMesh.frame_incidence _ hN
  · intro x src h
    have e := srcN_of_parse h
    have hl := (hV x src h).2.2
    simp only [hl,layoutOf,ExteriorCount.layout,Kext,e]
    exact ExteriorMesh.label_partition _
  · intro x src h e he
    have hN : 1≤3*(BinarySource.compileSource src).triples := ExteriorCount.nSrc_pos x src h
    have hd := hDec x src h e he
    have en := srcN_of_parse h
    rw [en] at hd
    simp only [layoutOf,ExteriorCount.layout,Kext,en]
    exact ExteriorDecode.decode_sound _ hN e hd

/-- The classification of the executable target under the contract. -/
theorem classification_from_contract (bodyW : W → W) (enc : BinaryTarget.Data → W)
    (bodyData : W → BinaryTarget.Data) (extW : W → W) (geo : W → W → Bool)
    (hbody : PolyTime bodyW) (hext : PolyTime extW)
    (hEnc : EncodeSpec enc) (hMean : BodyMeaning bodyW enc bodyData) (hV : TheoremVSpec bodyData)
    (hDec : ExtDecodes extW) (hB : CanonicalSpec extW)
    (hCheck : CheckSpec (fun x => meshOf (bodyData x)) geo)
    (hUa : UaSpec (fun x => meshOf (bodyData x)) extW)
    (hH2a : H2aSpec (fun x => meshOf (bodyData x)))
    (hH2b : H2bSpec (fun x => meshOf (bodyData x)))
    (hUb : UbSpec (fun x => meshOf (bodyData x)) extW geo) :
    NPComplete BinaryTarget.language ∧ BinaryMetricSharpPComplete BinaryTarget.count :=
  SectionG.TargetClassificationFromReduction.target_classification
    (reduction_from_contract bodyW enc bodyData extW geo hbody hext hEnc hMean hV hDec hB
      hCheck hUa hH2a hH2b hUb)

end ConvexUnfolding.SectionI.Interface
