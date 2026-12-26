module

public import ConvexUnfolding.Nets.Heights.Frozen
public import ConvexUnfolding.Polyhedron.PointwiseEvaluation
public import ConvexUnfolding.Polyhedron.Source.BinarySourceAssembly

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Module `ConvexUnfolding.Nets.Body.Defs`,
namespace `ConvexUnfolding.SectionI.Con` (shared with S's `ConvexUnfolding.Nets.Heights.Frozen`,
which provides `relief`, `boxPoint`, `relief_box`, `relief_spec`, `scheduleWith`,
`schedule_rule_with`; nothing of S is redefined here).

Definitions (literal ports of the reference program and
the reference program):

* `preliminary x` / `reference H x`: Python `construct_reference(weights, T, L, xi)` at
  `(L, xi) = (0, 0)` and at `(compressionBits H, 2^-(2H+12))`, i.e. the `BinarySourceAssembly.construct` with S's frozen relief rule.
* `facetLabels o`, `vertexCount o = 901 + N`; `vertexExpr o v`: the expression point of
  label `v`, read as the corner with label `v` of the first facet of `o.facets` (in the
  order of `fullLabels N`) that carries `v`. `Spec.vertexExpr_store` proves that this is
  the keyed point store `(macroOverlay …).points v` of the construction.
* `refPoint o v`: the reference point (`u = 0`, the jet values `totalJet … .value` that
  `checkBody` certifies as `Coordinate.reference`).
* `ratBits q = max(bitlen |num|, bitlen den)` (Python bit size), `Cp o` (Python
  `projected_coordinate_bits`, max over `x, y` of the `901+N` reference points),
  `heightBits o` (Python `unsqueezed_height_bits`), `Cv o = max (Cp o) (heightBits o)`
  (the `cv` of `reduce_word`); `Cp_le_Cv`.
* `schedule H x := scheduleWith Cp Cv H x`, `schedule_rule` (from S's
  `schedule_rule_with`).
* `physicalPoint o s v = (x_v(s²), y_v(s²), s·h_v(s²))`, `sortLabel` (Python
  `tuple(sorted(face))`), `facetRecord` (sorted label triple, `2·physicalArea(s²)`),
  `physicalBodyAt o k` (Python `physical_body` at `squeeze = 2^-k`: vertices in label
  order `0 … 900+N`, records sorted lexicographically by label triple),
  `physicalBody H x`, `bodyData H x = (physicalBody H x).data`.

Nothing geometric is proved here: no convexity, no positivity, no strict support, no
size bound. The agreement of Lean labels with Python vertex indices and of `checkBody`
with Python `coordinate_certificate` is the inherited binding (docstrings),
not re-proved. Python sorts records by `(face, area)`; here the sort key is the face
alone (stable merge sort); the two agree whenever the face triples are distinct, which
Python asserts. The global geometric NP/#P classification is **not** proved.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.ExprSafety ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.LiteralBodyCertificate
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength reliefExponent compressionBits squeezePower)
open ConvexUnfolding.SectionI.Interface (W srcN srcT PhysicalBody)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

/-! ## Reference constructions -/

/-- Python `construct_reference(weights, T, compression_bits=0, parameter=0)` (pass 1). -/
def preliminary (x : W) : Option Output := Interface.referenceOf relief x 0 0

/-- Python `construct_reference` at `L = compressionBits H`, `xi = 2^-(2H+12)` (pass 2). -/
def reference (H : W → Nat) (x : W) : Option Output :=
  Interface.referenceOf relief x (compressionBits (H x)) (1/power (reliefExponent (H x)))

/-! ## Vertices of an output -/

/-- Number of sources `N` recorded in an output. -/
def nOf (o : Output) : Nat := o.compiled.weights.length

/-- Number of vertices `901 + N`. -/
def vertexCount (o : Output) : Nat := 901+nOf o

/-- The label triples of `o.facets`, in order (`fullLabels N`). -/
def facetLabels (o : Output) : List HistoryPlan.Labels :=
  SectionD.SourceReferenceSplice.fullLabels (nOf o)

/-- The corner of facet `f` with label `v` in the label triple `q`. -/
def cornerOf (v : Nat) (q : HistoryPlan.Labels) (f : EFacet) : Option E3 :=
  if q.1=v then some f.p0 else if q.2.1=v then some f.p1 else if q.2.2=v then some f.p2 else none

/-- The expression point of label `v`: the first facet corner carrying `v`. -/
def vertexExpr (o : Output) (v : Nat) : Option E3 :=
  ((facetLabels o).zip o.facets).findSome? (fun p => cornerOf v p.1 p.2)

/-- `vertexExpr` with the zero point as default (never used on actual labels). -/
def vertexE3 (o : Output) (v : Nat) : E3 := (vertexExpr o v).getD ⟨0,0,0⟩

/-- The reference point (`u = 0`) of vertex label `v`: the certified reference values. -/
def refPoint (o : Output) (v : Nat) : RationalArea.Q3 :=
  ⟨(totalJet (vertexE3 o v).x).value,(totalJet (vertexE3 o v).y).value,
    (totalJet (vertexE3 o v).z).value⟩

/-! ## Coordinate bit sizes -/

/-- Python `max(abs(q.numerator).bit_length(), q.denominator.bit_length())`. -/
def ratBits (q : Rat) : Nat := max (bitLength q.num.natAbs) (bitLength q.den)

/-- Maximum of a list of naturals (`0` for the empty list). -/
def maxList (l : List Nat) : Nat := l.foldr max 0

/-- Python `projected_coordinate_bits`: max bit size of the projected reference coordinates. -/
def Cp (o : Output) : Nat :=
  maxList ((List.range (vertexCount o)).map fun v => max (ratBits (refPoint o v).x) (ratBits (refPoint o v).y))

/-- Python `unsqueezed_height_bits`: max bit size of the reference heights. -/
def heightBits (o : Output) : Nat :=
  maxList ((List.range (vertexCount o)).map fun v => ratBits (refPoint o v).z)

/-- `cv = max(projected_coordinate_bits, unsqueezed_height_bits)` of `reduce_word`. -/
def Cv (o : Output) : Nat := max (Cp o) (heightBits o)

theorem Cp_le_Cv (o : Output) : Cp o≤Cv o := Nat.le_max_left _ _

/-! ## Schedule (S's parametric schedule at CON's `Cp`, `Cv`) -/

/-- The design notes `schedule`. -/
def schedule (H : W → Nat) (x : W) : Interface.Schedule := scheduleWith Cp Cv H x

/-- The design notes `schedule_rule`. -/
theorem schedule_rule (H : W → Nat) (hH : ∀ x, 1≤H x) :
    ∀ x src o, BinarySource.parse x=some src → reference H x=some o →
      Interface.ScheduleRule x o.certificate (schedule H x) ∧ (schedule H x).H=H x ∧
      (schedule H x).Cp=Cp o ∧ (schedule H x).Cv=Cv o :=
  schedule_rule_with Cp Cv Cp_le_Cv H hH

/-! ## Physical body (Python `physical_body`) -/

/-- Physical vertex `(x_v(s²), y_v(s²), s·h_v(s²))`. -/
def physicalPoint (o : Output) (s : Rat) (v : Nat) : RationalArea.Q3 :=
  ⟨PointwiseEvaluation.value (s*s) (vertexE3 o v).x,PointwiseEvaluation.value (s*s) (vertexE3 o v).y,
    s*PointwiseEvaluation.value (s*s) (vertexE3 o v).z⟩

/-- Python `tuple(sorted(face))`. -/
def sortLabel (q : HistoryPlan.Labels) : BinaryTarget.FacetLabel :=
  let lo := min q.1 (min q.2.1 q.2.2)
  let hi := max q.1 (max q.2.1 q.2.2)
  ⟨lo,q.1+q.2.1+q.2.2-lo-hi,hi⟩

/-- One facet record `(sorted triple, 2·area)` at squeeze `s`. -/
def facetRecord (s : Rat) (p : HistoryPlan.Labels × EFacet) : BinaryTarget.FacetLabel × Rat :=
  (sortLabel p.1,2*PointwiseEvaluation.value (s*s) (physicalArea p.2))

/-- Lexicographic order of label triples. -/
def labelLE (f g : BinaryTarget.FacetLabel) : Bool :=
  decide (f.a<g.a ∨ (f.a=g.a ∧ (f.b<g.b ∨ (f.b=g.b ∧ f.c≤g.c))))

/-- Record order: by label triple. -/
def recordLE (r t : BinaryTarget.FacetLabel × Rat) : Bool := labelLE r.1 t.1

/-- The squeeze `s = 2^-k`. -/
def squeezeOf (k : Nat) : Rat := 1/power k

/-- The unsorted facet records of an output at squeeze `s`. -/
def records (o : Output) (s : Rat) : List (BinaryTarget.FacetLabel × Rat) :=
  ((facetLabels o).zip o.facets).map (facetRecord s)

/-- Python `physical_body(reference, build_family(s*s, reference), s)` with `s = 2^-k`. -/
def physicalBodyAt (o : Output) (k : Nat) : PhysicalBody :=
  ⟨(List.range (vertexCount o)).map (physicalPoint o (squeezeOf k)),
    (records o (squeezeOf k)).mergeSort recordLE⟩

/-- The design notes `physicalBody`: the physical body at the scheduled squeeze power
(empty record when the reference construction fails, i.e. on malformed words). -/
def physicalBody (H : W → Nat) (x : W) : PhysicalBody :=
  match reference H x with
  | some o => physicalBodyAt o (schedule H x).k
  | none => ⟨[],[]⟩

/-- The design notes `bodyData`. -/
def bodyData (H : W → Nat) (x : W) : BinaryTarget.Data := (physicalBody H x).data

end ConvexUnfolding.SectionI.Con
