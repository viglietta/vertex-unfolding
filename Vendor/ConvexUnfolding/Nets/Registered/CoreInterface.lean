module

public import ConvexUnfolding.Nets.Registered.ConBody
public import ConvexUnfolding.Nets.Registered.Budgeted

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Interface between REG (circuit data, coreW) and REG2 (certificate, schedule, lookup, sort)

Module `ConvexUnfolding.Nets.Registered.CoreInterface`. Companion document:
the design notes (binding).

This module fixes, as Lean definitions:

* the **word format of facet circuits as data** produced by REG's registered
  `BinarySourceAssembly.construct`: an SSA program over the inherited
  `SectionC.CircuitProgram.Instruction` (relation `InstrRep`, `ProgRep`) together with the
  register indices of the twelve coordinates of every facet (`PointRep`, `FacetRep`), related to
  the actual `List EFacet` by `CircuitsRep w nodes fs` (the nodes are those computed by the
  unchanged `CircuitProgram.run [] p`, so the facet expressions are *syntactically* the
  register expressions);
* the **specifications REG2 must prove** (Props, data-free): `CertWSpec`, `CpCvWSpec`,
  `SqueezeWSpec`, `SqueezeBound`, `VertexWSpec`, `SortLabelWSpec`, `SortWSpec`.

Nothing is proved here except that the definitions typecheck; until REG2 delivers, REG's
`coreW` takes the REG2 programs as arguments with these Props as hypotheses.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents)
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.ExprSafety (E3)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction Node)

/-! ## Circuits as data -/

/-- One SSA instruction word: a binary tag `natBits k` paired with its operands.
Tags: `0` constant, `1` parameter (`[]`), `2` negate `a`,
`3` add `a b`, `4` multiply `a b`, `5` inverse `a`; register indices are binary
(`value`), operand pairs are `pairWords a b`. -/
def InstrRep (w : W) : Instruction → Prop
  | .constant q => ∃r, w=pairWords (natBits 0) r ∧ Represents r q
  | .parameter => w=pairWords (natBits 1) []
  | .negate a => ∃aw, w=pairWords (natBits 2) aw ∧ value aw=a
  | .add a b => ∃aw bw, w=pairWords (natBits 3) (pairWords aw bw) ∧ value aw=a ∧ value bw=b
  | .multiply a b => ∃aw bw, w=pairWords (natBits 4) (pairWords aw bw) ∧ value aw=a ∧ value bw=b
  | .inverse a => ∃aw, w=pairWords (natBits 5) aw ∧ value aw=a

/-- An SSA program word: the encoded list of its instruction words. -/
def ProgRep (w : W) (p : List Instruction) : Prop :=
  ∃ws, w=encodeList ws ∧ ListRel InstrRep ws p

/-- A binary register index whose node carries exactly the expression `e`. -/
def IdxRep (nodes : List Node) (w : W) (e : Expr) : Prop :=
  ∃n, nodes[value w]?=some n ∧ n.expression=e

/-- A point word `pairWords ix (pairWords iy iz)` of register indices. -/
def PointRep (nodes : List Node) (w : W) (p : E3) : Prop :=
  ∃ix iy iz, w=pairWords ix (pairWords iy iz) ∧ IdxRep nodes ix p.x ∧ IdxRep nodes iy p.y ∧
    IdxRep nodes iz p.z

/-- A facet word `pairWords p0 (pairWords p1 (pairWords p2 normal))` of point words. -/
def FacetRep (nodes : List Node) (w : W) (f : SectionC.LiteralStellarBirth.EFacet) : Prop :=
  ∃w0 w1 w2 wn, w=pairWords w0 (pairWords w1 (pairWords w2 wn)) ∧ PointRep nodes w0 f.p0 ∧
    PointRep nodes w1 f.p1 ∧ PointRep nodes w2 f.p2 ∧ PointRep nodes wn f.normal

/-- **The circuit-body word** `pairWords prog (encodeList facetWords)` represents the facet list
`fs`, the SSA program evaluating (by the unchanged `CircuitProgram.run []`) to `nodes`. -/
def CircuitsRep (w : W) (nodes : List Node) (fs : List SectionC.LiteralStellarBirth.EFacet) : Prop :=
  ∃(p : List Instruction) (pw : W) (fws : List W), w=pairWords pw (encodeList fws) ∧ ProgRep pw p ∧
    SectionC.CircuitProgram.run [] p=some nodes ∧ ListRel (FacetRep nodes) fws fs

/-! ## What REG2 provides (specifications only) -/

/-- Registered `checkBody`: on a circuit-body word, the error and domain powers of the
certificate, binary, as `pairWords A A0`. -/
def CertWSpec (certW : W → W) : Prop :=
  ∀w nodes fs (cert : SectionC.LiteralBodyCertificate.Certificate), CircuitsRep w nodes fs →
    SectionC.LiteralBodyCertificate.checkBody fs=some cert →
      ∃aw a0w, certW w=pairWords aw a0w ∧ value aw=cert.error ∧ value a0w=cert.domain

/-- Registered `Con.Cp`, `Con.Cv`: input `pairWords nw circuitWord` with `value nw = Con.nOf o`,
output `pairWords cp cv`, binary. -/
def CpCvWSpec (cpcvW : W → W) : Prop :=
  ∀(o : SectionD.BinarySourceAssembly.Output) (nw w : W) nodes, value nw=Con.nOf o →
    CircuitsRep w nodes o.facets →
      ∃cpw cvw, cpcvW (pairWords nw w)=pairWords cpw cvw ∧ value cpw=Con.Cp o ∧ value cvw=Con.Cv o

/-- Registered `squeezePower ∘ withDefaults`: all seven inputs binary, output binary `k`. -/
def SqueezeWSpec (squeezeW : W → W) : Prop :=
  ∀nw tw hw aw a0w cvw cpw : W,
    value (squeezeW (pairWords nw (pairWords tw (pairWords hw (pairWords aw (pairWords a0w
      (pairWords cvw cpw)))))))=
    SectionB.FiniteSchedule.squeezePower (SectionB.FiniteSchedule.withDefaults (value nw) (value tw)
      (value hw) (value aw) (value a0w) (value cvw) (some (value cpw)))

/-- Linear size of the squeeze power in its unary-sized arguments (explicit numerals wanted). -/
def SqueezeBound (c d : Nat) : Prop :=
  ∀N T H A A0 Cv Cp : Nat,
    SectionB.FiniteSchedule.squeezePower (SectionB.FiniteSchedule.withDefaults N T H A A0 Cv (some Cp))≤
      c*(N+SectionB.FiniteSchedule.bitLength T+H+A+A0+Cv+Cp)+d

/-- Registered vertex lookup: input `pairWords nw circuitWord`; output the encoded list of the
point words (register indices) of `Con.vertexE3 o v` for `v < Con.vertexCount o`. -/
def VertexWSpec (vertW : W → W) : Prop :=
  ∀(o : SectionD.BinarySourceAssembly.Output) (nw w : W) nodes, value nw=Con.nOf o →
    CircuitsRep w nodes o.facets →
      ∃pws : List W, vertW (pairWords nw w)=encodeList pws ∧ pws.length=Con.vertexCount o ∧
        ∀v (hv : v<pws.length) e, Con.vertexExpr o v=some e → PointRep nodes (pws[v]'hv) e

/-- Registered `Con.sortLabel` on a binary label triple `pairWords a (pairWords b c)`. -/
def SortLabelWSpec (sortLabelW : W → W) : Prop :=
  ∀aw bw cw : W, ∃x y z, sortLabelW (pairWords aw (pairWords bw cw))=pairWords x (pairWords y z) ∧
    (⟨value x,value y,value z⟩ : BinaryTarget.FacetLabel)=Con.sortLabel (value aw,value bw,value cw)

/-- Registered stable merge sort of face-record words by `Con.recordLE`. -/
def SortWSpec (sortW : W → W) : Prop :=
  ∀(ws : List W) (rs : List (BinaryTarget.FacetLabel × Rat)), ListRel RepresentsFace ws rs →
    ∃ws' : List W, sortW (encodeList ws)=encodeList ws' ∧ ListRel RepresentsFace ws' (rs.mergeSort Con.recordLE)

end ConvexUnfolding.SectionI.Reg
