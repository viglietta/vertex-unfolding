module

public import ConvexUnfolding.Nets.Registered.Vertex

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Primed REG2 specifications

Module `ConvexUnfolding.Nets.Registered.Specs`, namespace `ConvexUnfolding.SectionI.Reg2`.

Definitions (data-free `Prop`s; the replacements of `Reg.VertexWSpec`, `Reg.CpCvWSpec`,
`Reg.CertWSpec` of the design notes §3, see the design notes):

* `VertexWSpec'`: `Reg.VertexWSpec` plus `value nw ≤ nw.length + 901`;
* `NodesFit0 B nodes := Reg.NodesFit B nodes 0` (every register value at `u = 0` has canonical
  size `ratSize ≤ |B|`);
* `CpCvWSpec'`: budget word first, plus the bound on `nw`, the coverage hypothesis
  `∀ v < vertexCount o, (vertexExpr o v).isSome` and `NodesFit0 B nodes`;
* `annSize`, `AnnFit B nodes` (every register annotation — jet value, jet slope, the three
  majorant exponents, the domain — has total canonical binary size `≤ |B|`);
* `CertWSpec'`: budget word first, plus `AnnFit B nodes`.

Proved here: `vertWOf_spec' : LabelsSpecU labelsW → VertexWSpec' (vertWOf labelsW)`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg2

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open ConvexUnfolding.SectionI.Reg (natBits ratSize NodesFit LabelsSpecU PointRep CircuitsRep)
open ConvexUnfolding.SectionC.CircuitProgram (Node)

/-- **`VertexWSpec'`**: `Reg.VertexWSpec` with the side condition `value nw ≤ nw.length + 901`. -/
def VertexWSpec' (vertW : W → W) : Prop :=
  ∀(o : SectionD.BinarySourceAssembly.Output) (nw w : W) nodes, value nw=Con.nOf o →
    value nw≤nw.length+901 → CircuitsRep w nodes o.facets →
      ∃pws : List W, vertW (pairWords nw w)=encodeList pws ∧ pws.length=Con.vertexCount o ∧
        ∀v (hv : v<pws.length) e, Con.vertexExpr o v=some e → PointRep nodes (pws[v]'hv) e

theorem vertWOf_spec' (labelsW : W → W) (hL : LabelsSpecU labelsW) : VertexWSpec' (vertWOf labelsW) :=
  vertWOf_spec labelsW hL

/-- Every register value at `u = 0` has canonical size at most `|B|`. -/
def NodesFit0 (B : W) (nodes : List Node) : Prop := NodesFit B nodes 0

/-- **`CpCvWSpec'`**: input `pairWords B (pairWords nw circuitWord)`. -/
def CpCvWSpec' (cpcvW : W → W) : Prop :=
  ∀(B : W) (o : SectionD.BinarySourceAssembly.Output) (nw w : W) nodes, value nw=Con.nOf o →
    value nw≤nw.length+901 → CircuitsRep w nodes o.facets →
    (∀v, v<Con.vertexCount o → (Con.vertexExpr o v).isSome) → NodesFit0 B nodes →
      ∃cpw cvw, cpcvW (pairWords B (pairWords nw w))=pairWords cpw cvw ∧
        value cpw=Con.Cp o ∧ value cvw=Con.Cv o

/-- Canonical binary size of an optional exponent (`0` for `none`). -/
def oSize : Option Nat → Nat
  | none => 0
  | some k => (natBits k).length+1

/-- Canonical binary size of an annotation. -/
def annSize (a : SectionC.AnalyticCircuit.Annotation) : Nat :=
  ratSize a.jet.value+ratSize a.jet.slope+oSize a.bounds.value+oSize a.bounds.first+
    oSize a.bounds.second+(natBits a.domain).length

/-- Every register annotation has canonical size at most `|B|`. -/
def AnnFit (B : W) (nodes : List Node) : Prop :=
  ∀(i : Nat) (n : Node), nodes[i]?=some n → annSize n.annotation≤B.length

/-- **`CertWSpec'`**: input `pairWords B circuitWord`. -/
def CertWSpec' (certW : W → W) : Prop :=
  ∀(B w : W) nodes fs (cert : SectionC.LiteralBodyCertificate.Certificate), CircuitsRep w nodes fs →
    AnnFit B nodes → SectionC.LiteralBodyCertificate.checkBody fs=some cert →
      ∃aw a0w, certW (pairWords B w)=pairWords aw a0w ∧ value aw=cert.error ∧ value a0w=cert.domain

end ConvexUnfolding.SectionI.Reg2
