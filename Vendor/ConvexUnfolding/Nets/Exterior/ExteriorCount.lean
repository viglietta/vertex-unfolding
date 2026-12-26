module

public import ConvexUnfolding.Nets.Exterior.ExteriorDecode

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The all-mask count for the concrete exterior mesh, labels and `decode`

Specializes the theorem
`AllMaskCount.all_mask_count` to the concrete `Layout` of the actual mesh
(`ExteriorMesh`) and to `extAcc = extAccept N acc = decode N && acc`
(`ExteriorDecode`), with `N = 3r` sources.

Proved here: `all_mask_count_exterior`, in which the three combinatorial hypotheses
`hFrame`, `hLabels`, `hDecode` of `all_mask_count` are discharged
(`frame_incidence`, `label_partition`, `decode_sound`; `N ≥ 1` comes from the
compiled source, `r ≥ 5`). The remaining hypotheses are exactly `hCheck`, `hUa`,
`hH2a`, `hH2b`, `hUb` of `all_mask_count`, unchanged, for this layout:

* `hCheck`: acceptance of a mask = dual spanning tree of the actual incidences and
  the geometric test `geo` (V and the definition of `check_mask`);
* `hUa`, `hH2a`, `hH2b`, `hUb`: Propositions 4.6/U(a), H2'(a1), H2'(b), U(b).

`chk`, `geo` and the geometric exterior test `acc` (Python `accepts_exterior`,
tests X1-X2) remain abstract predicates. Nothing here concerns `BinaryTarget.count`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionH.CountingExterior.ExteriorCount

open Complexity ConvexUnfolding.MachineCounting ConvexUnfolding.CountingBridge ConvexUnfolding.SectionG
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchCuts
  ConvexUnfolding.SectionG.DoubletClassification ConvexUnfolding.SectionG.AllMaskCount
  ConvexUnfolding.CountingSimplePadding
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
  ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

/-- The labelled mesh of the scheduled body with `N` sources: `2697 + 3N` sorted labels,
2697 exterior labels, 1797 source-free faces, actual incidences and ports. -/
def layout (N : Nat) : Layout where
  nE := 2697+3*N
  nX := 2697
  nQ := 1797
  extEnds := extEnds N
  port := port N
  portOuter := portOuter N
  extPos := extPos N
  srcPos := srcPos N
  posLabel := posLabel N

/-- Number of sources of the compiled instance. -/
abbrev nSrc (src : BinarySource.Source) : Nat := 3*(BinarySource.compileSource src).triples

theorem nSrc_pos (bits : Word) (src : BinarySource.Source) (hp : BinarySource.parse bits=some src) :
    1≤nSrc src := by
  have h := (BinarySource.compiled_contract bits (BinarySource.compileSource src)
    (by simp [BinarySource.compile,hp])).1
  unfold nSrc; omega

/-- **The all-mask count for the concrete exterior.** For the actual compiled CNS source,
the concrete layout and `extAcc = decode && acc`:
`#accepted masks = 2^r * #(decoded exteriors passing acc) * BinarySource.count bits`,
under the remaining (geometric / acceptance) hypotheses `hCheck`, `hUa`, `hH2a`, `hH2b`,
`hUb` of `AllMaskCount.all_mask_count`. -/
theorem all_mask_count_exterior (bits : Word) (src : BinarySource.Source) (chk geo acc : Word → Bool)
    (hp : BinarySource.parse bits=some src)
    (hCheck : ∀m, m.length=(layout (nSrc src)).nE → (chk m=true ↔
      FullTree (nSrc src) 1797 2697 (extEnds (nSrc src)) (ext (layout (nSrc src)) m)
        (srcOf src (layout (nSrc src)) m) ∧ geo m=true))
    (hUa : ∀m, m.length=(layout (nSrc src)).nE → chk m=true →
      extAccept (nSrc src) acc (ext (layout (nSrc src)) m)=true)
    (hH2a : ∀m, m.length=(layout (nSrc src)).nE → chk m=true → ∀o,
      IsOwnerWord (nSrc src) (srcOf src (layout (nSrc src)) m) o →
      SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun x => x==0))≤
        (BinarySource.compileSource src).target ∧
      SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun x => x==1))≤
        2*(BinarySource.compileSource src).target ∧
      ∀i, i<nSrc src → o.getD i 0≠2)
    (hH2b : ∀m, m.length=(layout (nSrc src)).nE → chk m=true → ∀ss,
      ss.length=(BinarySource.compileSource src).triples →
      IsOwnerWord (nSrc src) (srcOf src (layout (nSrc src)) m) (CountingPadding.owners (liftBits ss)) →
      ∀t, t<(BinarySource.compileSource src).triples →
        ((srcOf src (layout (nSrc src)) m).drop (9*t)).take 9≠badBlock (ss.getD t false))
    (hUb : ∀e σ β, extAccept (nSrc src) acc e=true → σ.length=nSrc src →
      SATWeights.choose (BinarySource.compileSource src).weights σ=(BinarySource.compileSource src).target →
      β.length=(BinarySource.compileSource src).triples →
      geo (forwardMask (layout (nSrc src)) σ β e)=true) :
    countWords (2697+3*nSrc src) chk=
      2^(BinarySource.compileSource src).triples*countWords 2697 (extAccept (nSrc src) acc)*
        BinarySource.count bits := by
  have hN := nSrc_pos bits src hp
  exact all_mask_count bits src (layout (nSrc src)) chk geo (extAccept (nSrc src) acc) hp
    (frame_incidence (nSrc src) hN) (label_partition (nSrc src)) hCheck
    (fun e he => decode_sound (nSrc src) hN e (by
      unfold extAccept at he; simp only [Bool.and_eq_true] at he; exact he.1))
    hUa hH2a hH2b hUb

end ConvexUnfolding.SectionH.CountingExterior.ExteriorCount
