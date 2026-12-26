module

public import ConvexUnfolding.Nets.Assembly.ReductionPrograms
public import ConvexUnfolding.Nets.Fibers.AllMaskCount
public import ConvexUnfolding.Nets.Assembly.NormalizerProgram

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The multiplicative reduction from named geometric hypotheses

Two forms, both giving a term of
`MultiplicativePolyReduction BinarySource.count BinaryTarget.count`.

`reduction_from_geometry_normalizer` takes

* a registered constructor `body` and a registered normalizer program `gRaw`
  (`hbody`, `hg`: their all-input `PolyTime`), and
* named per-instance hypotheses on valid CNS source words, stated about the
  unchanged definitions `BinaryTarget.parseMesh`, `MaskAdapter.check`,
  `BinarySource.compileSource` and the combinatorial predicates
  `FrameIncidence`, `LabelPartition`, `FullTree`, `DecodedForest`,
  `IsOwnerWord`, `badBlock`, `forwardMask`.

`reduction_from_geometry` (final form) replaces `gRaw` by the registered
normalizer `Normalizer.normalizerW extW K` built from a registered
exterior-acceptance decider `extW` and the constant exterior label count `K`,
and fixes the two counts of the layout, so that its hypotheses are: `PolyTime`
of `body` and `extW`, and the per-instance statements `hParse`, `hCanonical`,
`hFrame`, `hLabels`, `hCheck`, `hDecode`, `hUa`, `hH2a`, `hH2b`, `hUb`.

The count identity is not assumed: it is derived from
`SectionG.AllMaskCount.all_mask_count`. Positivity of the normalizer is not
assumed: it is derived from Theorem B in the form "some exterior word of the
right length is accepted" (`hCanonical`). Invalid source words, the factor
`2^r`, the positivity of the factor and the running time of query and factor
are discharged by `Reduction.Programs` and `Reduction.Normalizer`.

The data `mesh`, `L`, `geo` (and `extAcc` in the first form) are explicit
function arguments, not structure fields; every property of them is a named
hypothesis. Nothing here proves any of those hypotheses, and no unconditional
hardness is asserted.
-/

@[expose] public section
namespace ConvexUnfolding.SectionH.Reduction.Geometry

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.MachineCounting ConvexUnfolding.CountingBridge
open ConvexUnfolding.CountingSimplePadding
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionH.Reduction.SourceShape
open ConvexUnfolding.SectionH.Reduction.Programs
open ConvexUnfolding.SectionH.Reduction.Normalizer

/-- The target count of a word that parses to a mesh. -/
theorem count_of_parseMesh (w : W) (m : MaskAdapter.Mesh) (h : BinaryTarget.parseMesh w=some m) :
    BinaryTarget.count w=countWords m.edges.length (MaskAdapter.check m) := by
  unfold BinaryTarget.count
  rw [h]

/-- **The multiplicative reduction from named geometric hypotheses.**

Hypotheses, for every valid source word `x` with `parse x = some src`
(`r = (compileSource src).triples`, `N = 3r`):

* `hbody`, `hg`: the constructor and the normalizer program are registered
  polynomial-time transducers (all inputs);
* `hParse`: the output word parses to the labelled mesh `mesh x` (Theorem V
  and the encoder);
* `hEdges`: the sorted label count of the layout is the edge count of the mesh;
* `hFactor`: the normalizer program outputs `G_raw = #accepted exterior words`;
* `hCanonical`: some exterior word is accepted (Theorem B);
* `hFrame`, `hLabels`, `hCheck`, `hDecode`, `hUa`, `hH2a`, `hH2b`, `hUb`: the
  hypotheses of `all_mask_count` for `chk = MaskAdapter.check (mesh x)`
  (see `ConvexUnfolding.Nets.Fibers.AllMaskCount` for their prose sources). -/
theorem reduction_from_geometry_normalizer (body gRaw : W → W)
    (mesh : W → MaskAdapter.Mesh) (L : W → Layout) (geo extAcc : W → W → Bool)
    (hbody : PolyTime body) (hg : PolyTime gRaw)
    (hParse : ∀x src, BinarySource.parse x=some src → BinaryTarget.parseMesh (body x)=some (mesh x))
    (hEdges : ∀x src, BinarySource.parse x=some src → (L x).nE=(mesh x).edges.length)
    (hFactor : ∀x src, BinarySource.parse x=some src → value (gRaw x)=countWords (L x).nX (extAcc x))
    (hCanonical : ∀x src, BinarySource.parse x=some src →
      ∃e0 : W, e0.length=(L x).nX ∧ extAcc x e0=true)
    (hFrame : ∀x src, BinarySource.parse x=some src →
      FrameIncidence (3*(BinarySource.compileSource src).triples) (L x).nQ (L x).nX (L x).extEnds
        (L x).port (L x).portOuter)
    (hLabels : ∀x src, BinarySource.parse x=some src →
      LabelPartition (L x).nE (L x).nX (3*(3*(BinarySource.compileSource src).triples))
        (L x).extPos (L x).srcPos (L x).posLabel)
    (hCheck : ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(L x).nE →
      (MaskAdapter.check (mesh x) m=true ↔
        FullTree (3*(BinarySource.compileSource src).triples) (L x).nQ (L x).nX (L x).extEnds
          (ext (L x) m) (srcOf src (L x) m) ∧ geo x m=true))
    (hDecode : ∀x src, BinarySource.parse x=some src → ∀e : W, extAcc x e=true →
      DecodedForest (3*(BinarySource.compileSource src).triples) (L x).nQ (L x).nX (L x).extEnds
        (L x).port (L x).portOuter e)
    (hUa : ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(L x).nE →
      MaskAdapter.check (mesh x) m=true → extAcc x (ext (L x) m)=true)
    (hH2a : ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(L x).nE →
      MaskAdapter.check (mesh x) m=true → ∀o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (L x) m) o →
      SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==0))≤
        (BinarySource.compileSource src).target ∧
      SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==1))≤
        2*(BinarySource.compileSource src).target ∧
      ∀i, i<3*(BinarySource.compileSource src).triples → o.getD i 0≠2)
    (hH2b : ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(L x).nE →
      MaskAdapter.check (mesh x) m=true → ∀ss : List Bool,
      ss.length=(BinarySource.compileSource src).triples →
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (L x) m)
        (CountingPadding.owners (liftBits ss)) →
      ∀t, t<(BinarySource.compileSource src).triples →
        ((srcOf src (L x) m).drop (9*t)).take 9≠badBlock (ss.getD t false))
    (hUb : ∀x src, BinarySource.parse x=some src → ∀e σ β : W, extAcc x e=true →
      σ.length=3*(BinarySource.compileSource src).triples →
      SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
      β.length=(BinarySource.compileSource src).triples → geo x (forwardMask (L x) σ β e)=true) :
    MultiplicativePolyReduction BinarySource.count BinaryTarget.count := by
  apply reduction_from_theorems_B_C body gRaw hbody hg
  · intro x src h
    rw [hFactor x src h]
    exact (countWords_pos_iff _ _).mpr (hCanonical x src h)
  · intro x src h
    rw [count_of_parseMesh (body x) (mesh x) (hParse x src h),← hEdges x src h,hFactor x src h]
    exact all_mask_count x src (L x) (MaskAdapter.check (mesh x)) (geo x) (extAcc x) h
      (hFrame x src h) (hLabels x src h) (hCheck x src h) (hDecode x src h) (hUa x src h)
      (hH2a x src h) (hH2b x src h) (hUb x src h)

/-- The classification of the executable target under the same hypotheses. -/
theorem classification_from_geometry_normalizer (body gRaw : W → W)
    (mesh : W → MaskAdapter.Mesh) (L : W → Layout) (geo extAcc : W → W → Bool)
    (hbody : PolyTime body) (hg : PolyTime gRaw)
    (hParse : ∀x src, BinarySource.parse x=some src → BinaryTarget.parseMesh (body x)=some (mesh x))
    (hEdges : ∀x src, BinarySource.parse x=some src → (L x).nE=(mesh x).edges.length)
    (hFactor : ∀x src, BinarySource.parse x=some src → value (gRaw x)=countWords (L x).nX (extAcc x))
    (hCanonical : ∀x src, BinarySource.parse x=some src →
      ∃e0 : W, e0.length=(L x).nX ∧ extAcc x e0=true)
    (hFrame : ∀x src, BinarySource.parse x=some src →
      FrameIncidence (3*(BinarySource.compileSource src).triples) (L x).nQ (L x).nX (L x).extEnds
        (L x).port (L x).portOuter)
    (hLabels : ∀x src, BinarySource.parse x=some src →
      LabelPartition (L x).nE (L x).nX (3*(3*(BinarySource.compileSource src).triples))
        (L x).extPos (L x).srcPos (L x).posLabel)
    (hCheck : ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(L x).nE →
      (MaskAdapter.check (mesh x) m=true ↔
        FullTree (3*(BinarySource.compileSource src).triples) (L x).nQ (L x).nX (L x).extEnds
          (ext (L x) m) (srcOf src (L x) m) ∧ geo x m=true))
    (hDecode : ∀x src, BinarySource.parse x=some src → ∀e : W, extAcc x e=true →
      DecodedForest (3*(BinarySource.compileSource src).triples) (L x).nQ (L x).nX (L x).extEnds
        (L x).port (L x).portOuter e)
    (hUa : ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(L x).nE →
      MaskAdapter.check (mesh x) m=true → extAcc x (ext (L x) m)=true)
    (hH2a : ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(L x).nE →
      MaskAdapter.check (mesh x) m=true → ∀o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (L x) m) o →
      SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==0))≤
        (BinarySource.compileSource src).target ∧
      SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==1))≤
        2*(BinarySource.compileSource src).target ∧
      ∀i, i<3*(BinarySource.compileSource src).triples → o.getD i 0≠2)
    (hH2b : ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(L x).nE →
      MaskAdapter.check (mesh x) m=true → ∀ss : List Bool,
      ss.length=(BinarySource.compileSource src).triples →
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (L x) m)
        (CountingPadding.owners (liftBits ss)) →
      ∀t, t<(BinarySource.compileSource src).triples →
        ((srcOf src (L x) m).drop (9*t)).take 9≠badBlock (ss.getD t false))
    (hUb : ∀x src, BinarySource.parse x=some src → ∀e σ β : W, extAcc x e=true →
      σ.length=3*(BinarySource.compileSource src).triples →
      SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
      β.length=(BinarySource.compileSource src).triples → geo x (forwardMask (L x) σ β e)=true) :
    NPComplete BinaryTarget.language ∧ BinaryMetricSharpPComplete BinaryTarget.count :=
  SectionG.TargetClassificationFromReduction.target_classification
    (reduction_from_geometry_normalizer body gRaw mesh L geo extAcc hbody hg hParse hEdges hFactor hCanonical
      hFrame hLabels hCheck hDecode hUa hH2a hH2b hUb)

/-- Exterior acceptance read off a registered decider on `pairWords x e`. -/
def extAccOf (extW : W → W) (x e : W) : Bool := (extW (pairWords x e)).headD false

/-- **The multiplicative reduction from named geometric hypotheses** (final form).

Compared with `reduction_from_geometry_normalizer`, the normalizer program is
built: it is `normalizerW extW K`, the registered count of accepted exterior
words of the constant length `K` (2697 for the construction). The remaining
data are a registered constructor `body` and a registered exterior-acceptance
decider `extW`; every hypothesis below is a named statement about them and the
unchanged definitions, for every valid source word `x`:

* `hbody`, `hext`: all-input `PolyTime` of the constructor and of the decider;
* `hParse`: the output word parses to the labelled mesh `mesh x` (Theorem V and the encoder);
* the layout `L x` supplies only incidence and position data; its two counts are
  fixed to `(mesh x).edges.length` and `K` inside the proof, so no count
  hypothesis on `L` is needed;
* `hCanonical`: some exterior word is accepted (Theorem B);
* `hFrame`, `hLabels` (constructor data), `hCheck` (V and `check_mask`), `hDecode`
  (definition of `decode`), `hUa` (Prop. 4.6 and U(a): V, H1, H2(a), T'),
  `hH2a` (H2'(a1)), `hH2b` (H2'(b)), `hUb` (Prop. U(b): V, T', R1). -/
theorem reduction_from_geometry (body : W → W)
    (extW : W → W) (K : Nat)
    (mesh : W → MaskAdapter.Mesh) (L : W → Layout) (geo : W → W → Bool)
    (hbody : PolyTime body) (hext : PolyTime extW)
    (hParse : ∀x src, BinarySource.parse x=some src → BinaryTarget.parseMesh (body x)=some (mesh x))
    (hCanonical : ∀x src, BinarySource.parse x=some src →
      ∃e0 : W, e0.length=K ∧ extAccOf extW x e0=true)
    (hFrame : ∀x src, BinarySource.parse x=some src →
      FrameIncidence (3*(BinarySource.compileSource src).triples) (L x).nQ K (L x).extEnds
        (L x).port (L x).portOuter)
    (hLabels : ∀x src, BinarySource.parse x=some src →
      LabelPartition (mesh x).edges.length K (3*(3*(BinarySource.compileSource src).triples))
        (L x).extPos (L x).srcPos (L x).posLabel)
    (hCheck : ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(mesh x).edges.length →
      (MaskAdapter.check (mesh x) m=true ↔
        FullTree (3*(BinarySource.compileSource src).triples) (L x).nQ K (L x).extEnds
          (extPart K (L x).extPos m) (srcOf src (L x) m) ∧ geo x m=true))
    (hDecode : ∀x src, BinarySource.parse x=some src → ∀e : W, extAccOf extW x e=true →
      DecodedForest (3*(BinarySource.compileSource src).triples) (L x).nQ K (L x).extEnds
        (L x).port (L x).portOuter e)
    (hUa : ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(mesh x).edges.length →
      MaskAdapter.check (mesh x) m=true → extAccOf extW x (extPart K (L x).extPos m)=true)
    (hH2a : ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(mesh x).edges.length →
      MaskAdapter.check (mesh x) m=true → ∀o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (L x) m) o →
      SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==0))≤
        (BinarySource.compileSource src).target ∧
      SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==1))≤
        2*(BinarySource.compileSource src).target ∧
      ∀i, i<3*(BinarySource.compileSource src).triples → o.getD i 0≠2)
    (hH2b : ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(mesh x).edges.length →
      MaskAdapter.check (mesh x) m=true → ∀ss : List Bool,
      ss.length=(BinarySource.compileSource src).triples →
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (L x) m)
        (CountingPadding.owners (liftBits ss)) →
      ∀t, t<(BinarySource.compileSource src).triples →
        ((srcOf src (L x) m).drop (9*t)).take 9≠badBlock (ss.getD t false))
    (hUb : ∀x src, BinarySource.parse x=some src → ∀e σ β : W, extAccOf extW x e=true →
      σ.length=3*(BinarySource.compileSource src).triples →
      SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
      β.length=(BinarySource.compileSource src).triples → geo x (glue (mesh x).edges.length (L x).posLabel e (srcWord (recover σ) β))=true) :
    MultiplicativePolyReduction BinarySource.count BinaryTarget.count := by
  let L' : W → Layout := fun x => { L x with nE := (mesh x).edges.length, nX := K }
  have hF : ∀x src, BinarySource.parse x=some src →
      value (normalizerW extW K x)=countWords (L' x).nX (extAccOf extW x) := by
    intro x src _
    rw [normalizerW_value]
    rfl
  exact reduction_from_geometry_normalizer body (normalizerW extW K) mesh L' geo (extAccOf extW)
    hbody (normalizerW_polyTime extW hext K) hParse (fun _ _ _ => rfl) hF hCanonical hFrame hLabels
    hCheck hDecode hUa hH2a hH2b hUb

/-- **Corollary.** The classification of the executable target under the
hypotheses of `reduction_from_geometry`. -/
theorem classification_from_geometry (body : W → W)
    (extW : W → W) (K : Nat)
    (mesh : W → MaskAdapter.Mesh) (L : W → Layout) (geo : W → W → Bool)
    (hbody : PolyTime body) (hext : PolyTime extW)
    (hParse : ∀x src, BinarySource.parse x=some src → BinaryTarget.parseMesh (body x)=some (mesh x))
    (hCanonical : ∀x src, BinarySource.parse x=some src →
      ∃e0 : W, e0.length=K ∧ extAccOf extW x e0=true)
    (hFrame : ∀x src, BinarySource.parse x=some src →
      FrameIncidence (3*(BinarySource.compileSource src).triples) (L x).nQ K (L x).extEnds
        (L x).port (L x).portOuter)
    (hLabels : ∀x src, BinarySource.parse x=some src →
      LabelPartition (mesh x).edges.length K (3*(3*(BinarySource.compileSource src).triples))
        (L x).extPos (L x).srcPos (L x).posLabel)
    (hCheck : ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(mesh x).edges.length →
      (MaskAdapter.check (mesh x) m=true ↔
        FullTree (3*(BinarySource.compileSource src).triples) (L x).nQ K (L x).extEnds
          (extPart K (L x).extPos m) (srcOf src (L x) m) ∧ geo x m=true))
    (hDecode : ∀x src, BinarySource.parse x=some src → ∀e : W, extAccOf extW x e=true →
      DecodedForest (3*(BinarySource.compileSource src).triples) (L x).nQ K (L x).extEnds
        (L x).port (L x).portOuter e)
    (hUa : ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(mesh x).edges.length →
      MaskAdapter.check (mesh x) m=true → extAccOf extW x (extPart K (L x).extPos m)=true)
    (hH2a : ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(mesh x).edges.length →
      MaskAdapter.check (mesh x) m=true → ∀o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (L x) m) o →
      SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==0))≤
        (BinarySource.compileSource src).target ∧
      SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==1))≤
        2*(BinarySource.compileSource src).target ∧
      ∀i, i<3*(BinarySource.compileSource src).triples → o.getD i 0≠2)
    (hH2b : ∀x src, BinarySource.parse x=some src → ∀m : W, m.length=(mesh x).edges.length →
      MaskAdapter.check (mesh x) m=true → ∀ss : List Bool,
      ss.length=(BinarySource.compileSource src).triples →
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (L x) m)
        (CountingPadding.owners (liftBits ss)) →
      ∀t, t<(BinarySource.compileSource src).triples →
        ((srcOf src (L x) m).drop (9*t)).take 9≠badBlock (ss.getD t false))
    (hUb : ∀x src, BinarySource.parse x=some src → ∀e σ β : W, extAccOf extW x e=true →
      σ.length=3*(BinarySource.compileSource src).triples →
      SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
      β.length=(BinarySource.compileSource src).triples → geo x (glue (mesh x).edges.length (L x).posLabel e (srcWord (recover σ) β))=true) :
    NPComplete BinaryTarget.language ∧ BinaryMetricSharpPComplete BinaryTarget.count :=
  SectionG.TargetClassificationFromReduction.target_classification
    (reduction_from_geometry body extW K mesh L geo hbody hext hParse hCanonical
      hFrame hLabels hCheck hDecode hUa hH2a hH2b hUb)

end ConvexUnfolding.SectionH.Reduction.Geometry
