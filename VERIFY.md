# Checking the two proofs

**Giovanni Viglietta** · [Research announcement](README.md) · [Geometric model](MODEL.md)

## Main results

[Results.lean](Results.lean) states both results. The theorem `linear_lower_bound_with_reflections_and_crossings` gives the lower bound on the number of pieces. The theorem `vertex_unfolding_all_64_variants` gives ∃ℝ-completeness for all 64 choices, both on general inputs and under the bounds of 12 sides per face and 25 faces per vertex.

## Contributions and sources

| Part | Description |
| --- | --- |
| [Original contributions](Results.lean) | We construct polyhedra requiring a linear number of pieces to unfold. A separate construction proves ∃ℝ-completeness for all 64 variants of vertex unfolding. |
| Shared work | The [running-time proofs](VertexMachine/Words.lean) use binary encodings and arithmetic routines shared with [net reconfiguration](https://github.com/viglietta/net-reconfiguration) and [sequential blooming](https://github.com/viglietta/sequential-blooming). We use these routines without assuming either project’s complexity results. |
| Adapted proofs | Three [modules in Bridge](licenses/README.md#adapted-proofs) adapt Robert D. Barish’s proofs of stack-machine simulation. We also use a selection of his registered list operations. |
| Bundled libraries | The [Vendor](Vendor/) directory contains the required parts of Robert D. Barish’s formalization, Mathlib and its supporting libraries. See [sources and licenses](licenses/README.md). |

The [Shared](Shared/) directory contains the modules reused from Sequential Blooming. [Foundations](Shared/Foundations/Bloom/) includes the lemmas on binary encodings. [Constructions](Shared/Constructions/Blooming/) includes the [arithmetic routines](Shared/Constructions/Blooming/SearchRat.lean) used in the running-time proofs.

## Offline verification

The [release archive](https://github.com/viglietta/vertex-unfolding/releases/download/proof/vertex-unfolding.zip) and the [repository](https://github.com/viglietta/vertex-unfolding) contain the same sources, including the libraries, their licenses and the Lake configuration. The [SHA-256 checksum](https://github.com/viglietta/vertex-unfolding/releases/download/proof/SHA256SUMS) refers to `vertex-unfolding.zip`.

With Lean 4.37.1 installed, run the following command in the project directory.

```sh
lake build
```

The build requires no downloads. A first build may take several hours. Set `LEAN_NUM_THREADS` to `1` before starting Lake to limit parallel compilation.

[Audit.lean](Audit.lean) checks the dependencies of every project theorem. It rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound`. To display the reports again, run

```sh
lake env lean Audit.lean
```

For an independent check of the compiled project declarations, run

```sh
lake env lean --run Replay.lean
```

[Replay.lean](Replay.lean) obtains the import order from Lake and replays the project declarations in the Lean kernel. It uses the compiled libraries as dependencies.

## Guide to the formal proof

| Subject | Lean sources |
| --- | --- |
| Geometric definitions | [Polyhedral spheres](Flare/Surface.lean#L72), [planar developments](Flare/Unfolding.lean#L12), [pieces](Flare/Unfolding.lean#L25) |
| Theorem 1 | [Overlap of three triangles](Flare/Packing.lean#L212), [at most two extensions](Flare/Obstruction.lean#L33), [piece count](Flare/Obstruction.lean#L92), [integer coordinates and face sizes](IntegerFamily.lean#L41) |
| Rules for vertex unfolding | [Six choices](VertexDecision/Variants.lean#L8), [orientations and orders](VertexDecision/Variants.lean#L46), [point contacts](VertexDecision/ContactOptions.lean#L13), [contact graph](VertexDecision/ContactOptions.lean#L21) |
| Encoding a system of equations | [Arithmetic tests](VertexDecision/Array.lean#L41), [tree of plates with rigid joints](VertexDecision/UniversalReference.lean#L40) |
| How much error is permissible? | [Separation bound](VertexDecision/DistancePrecision.lean#L70), [application to the plates](VertexDecision/UniversalReferenceMachine.lean#L35) |
| Repeated squaring | [Geometry of three plates](VertexDecision/NarrowPins.lean#L66), [one step](VertexDecision/Narrow.lean#L28), [the entire chain](VertexDecision/Narrow.lean#L48) |
| Simulating a rigid joint | [Two directions of rotation](VertexDecision/TenJoint.lean#L152), [alignment error](VertexDecision/UniversalReadJoint.lean#L53), [tree and plate count](VertexDecision/UniversalDecorWired.lean#L57) |
| Completing the surface | [Forced joins](VertexDecision/Shell.lean#L128), [equivalence for every choice of rules](VertexDecision/UniversalRoofRules.lean#L39) |
| Local bounds in Theorem 2 | [12 sides at a junction](VertexDecision/UniversalCompactSenseLength.lean#L18), [25 incident faces](VertexDecision/DiskShortSharp.lean#L110), [degree and incidence](VertexDecision/UniversalComplete.lean#L74) |
| Equivalent variants | [Removing segment contacts](VertexDecision/TreeHingeDense.lean#L51), [merging groups](VertexDecision/MergeContacts.lean#L34), [reduction to 34 cases](VertexDecision/DecisionClasses.lean#L27) |
| Polynomial running times | [Formulas to polyhedra](VertexDecision/UniversalComplete.lean#L30), [polyhedra to formulas](VertexDecision/UniversalTimeMembership.lean#L57) |
| Theorem 2 | [Definition of completeness](ValidGate.lean#L12), [all 64 variants with input validation](Results.lean#L54), [one reduction with both bounds](Results.lean#L67) |

## Theorem 1. The number of pieces

The statement [`linear_lower_bound_with_reflections_and_crossings`](Results.lean) uses [`unfoldsWithFaceReflectionsAndVertexCrossings`](Results.lean). Each face may be placed by any distance-preserving map, including a reflection. The interiors of distinct faces must be disjoint. We count every coincidence of two copies of a shared vertex as a connection, regardless of the cyclic order of the branches at that vertex.

[Flare.integer_vertex_unfolding_family](IntegerFamily.lean) takes an arbitrary natural number $n$. It constructs an embedded polyhedral sphere with a 3-connected graph, integer vertex coordinates, exactly $26n+54$ faces and at most 12 sides per face. It proves that every development in at most $k$ pieces satisfies $2n+2\le k$. It also proves existence of a development with all faces separated. The lower bound makes no assertion that $2n+2$ pieces suffice.

The [initial construction](Flare.lean) uses rational coordinates. We multiply all coordinates by a common denominator. The lemma `scale_pieces_iff` proves that scaling by any positive factor preserves the existence of a development in at most $k$ pieces for every $k$. Hence the minimum number of pieces is unchanged.

| Part of the construction | Lean source |
| --- | --- |
| The initial polyhedron and the extensions | [Stack](Flare/Stack.lean), [Sections](Flare/Sections.lean) |
| Coordinates and intersections | [Body](Flare/Body.lean), [Embedding](Flare/Embedding.lean), [SectionsHull](Flare/SectionsHull.lean) |
| The surface and its face sizes | [Sphere](Flare/Sphere.lean), [Sides](Flare/Sides.lean) |
| Overlap and the piece count | [Packing](Flare/Packing.lean), [Obstruction](Flare/Obstruction.lean) |

## Theorem 2. The decision problem

**Input conventions.** The binary input gives a list of integer coordinate triples and a list of vertex indices for each face. In a face list the order is immaterial. Out-of-range and repeated indices are rejected. Two distinct vertices are adjacent if two distinct faces contain both of them.

[VertexCanonical.lean](VertexCanonical.lean) checks the encoding. [ValidCriterion.lean](ValidCriterion.lean) proves that the geometric and combinatorial tests characterize the [required surfaces](MODEL.md). In particular, two faces must meet precisely in the convex hull of their common vertices. [ValidSeparate.lean](ValidSeparate.lean) proves that this condition can be tested by linear inequalities even when the faces meet along an edge or at one vertex. [ValidMachine.lean](ValidMachine.lean) gives polynomial-time checks for the surface and the two local bounds.

**From formulas to surfaces.** [Formula](VertexDecision/Formula.lean) uses variables over the reals, signed integer constants, addition, subtraction, multiplication, the comparisons $=$, $\le$ and $<$, and conjunction and disjunction. All variables are existentially quantified. [BinaryFormula](VertexDecision/BinaryFormula.lean) encodes the variable count in unary and the integer magnitudes in binary. [BinaryModels](VertexDecision/BinaryModels.lean) defines satisfiability and the meaning of a surface file.

[UniversalCompassReduction](VertexDecision/UniversalCompassReduction.lean) produces a single polyhedron for each input formula. [UniversalRoofRules](VertexDecision/UniversalRoofRules.lean) proves that the answer is correct for every choice of rules.

**From surfaces to formulas.** [FrameInvariant](VertexDecision/FrameInvariant.lean) proves that the formula has a solution exactly when the prescribed unfolding exists. [UniversalTimeCatalogue](VertexDecision/UniversalTimeCatalogue.lean) gives 34 polynomial-time translations covering all 64 choices. These translations also apply to polyhedra exceeding the local bounds.

## Running time and completeness

The model of computation is a deterministic one-tape Turing machine. [Results.lean](Results.lean) uses the definition `CompleteLanguage` in [ValidGate.lean](ValidGate.lean). It requires polynomial-time many-one reductions to and from the existential theory of the reals. Correctness holds on every binary word.

* `input_checks` proves that surface validity and the local bounds can be checked in polynomial time. An invalid word is sent to a false formula by the [reverse reduction](ValidGate.lean).
* `same_reduction` takes a formula to a polyhedron with at most 12 sides per face and at most 25 incident faces at a vertex. Some vertex has exactly 25 incident faces. All 64 answers agree with the truth of the formula.
* `vertex_unfolding_all_64_variants` gives completeness for each set of rules on general inputs and with both numerical bounds. It also handles the additional requirement that the maximum incidence be exactly 25 and that all variants agree. To accept such an input, it suffices to check the bounds and exhibit an unfolding satisfying all six restrictions. An unfolding of this kind works for every variant. This equivalence is proved in `simultaneous` in [ValidGate.lean](ValidGate.lean).

[Research announcement](README.md) · [Geometric model](MODEL.md) · [Sources and licenses](licenses/README.md)
