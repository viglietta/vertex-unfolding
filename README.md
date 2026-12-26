# Vertex unfolding of polyhedra with convex faces is ∃ℝ-complete

**Giovanni Viglietta** · Research announcement and Lean 4 formalization

A *vertex unfolding* of a polyhedron is a connected arrangement of its faces in the plane, with disjoint interiors, obtained by cutting along edges and retaining connections at common vertices. We do not require a continuous collision-free motion from the polyhedron to the planar arrangement.

[Demaine, Eppstein, Erickson, Hart and O’Rourke](https://erikdemaine.org/papers/VertexUnfolding_Kuperberg2003/paper.pdf#page=13) proved that every polyhedron with triangular faces admits a vertex unfolding. They asked whether the same holds if we only require the faces to be convex.

We consider embedded polyhedral spheres. Such a polyhedron is *topologically convex* if its vertices and edges form the graph of a convex polyhedron. In 2011, [Abel, Demaine and Demaine](https://2011.cccg.ca/PDFschedule/papers/paper85.pdf#page=3) constructed a topologically convex polyhedron with no vertex unfolding. Some of its faces are nonconvex. They conjectured that such an example exists with all faces convex.

We call a polygon *strictly convex* if all its interior angles are smaller than 180°. We assume that two faces sharing an edge are never coplanar.

## Main results

**Theorem 1.** For every integer $n\ge 0$, there exists a topologically convex polyhedron with $26n+54$ strictly convex faces that must be divided into **at least $2n+2$ pieces** for each piece to admit a vertex unfolding, even if individual faces may be reflected and crossing connections at vertices are allowed. Each face has at most 12 sides, and all vertex coordinates are integers.

Taking $n=0$ gives a 54-face counterexample. This answers the question of Demaine et al. in the negative and proves the conjecture of Abel et al. In fact, the number of pieces required can grow linearly with the number of faces.

**Theorem 2.** Given a topologically convex polyhedron with strictly convex faces and integer vertex coordinates, deciding whether it admits a vertex unfolding is **∃ℝ-complete**, even if every face has at most 12 sides and at most 25 faces meet at any vertex.

The proof includes a polynomial-time test that the input describes a polyhedron of the required kind. Invalid inputs are rejected.

## The 64 variants of vertex unfolding

Theorem 2 holds for all 64 variants obtained by imposing any subset of the six restrictions below.

At each vertex of the polyhedron we partition the incident faces into *groups*. Faces in the same group remain joined at that vertex, so their copies of the vertex must coincide in the plane. A group may consist of a single face. The joins must connect all the faces. Two faces may touch in the plane without being joined there.

Two groups *interleave* in a cyclic order if four of their faces occur in the order $A,B,A,B$, where $A$ and $B$ denote the groups.

1. **Reflections.** Every face has its exterior side up. If this restriction is omitted, individual faces may be reflected.
2. **Order on the polyhedron.** At each vertex, distinct groups do not interleave in the cyclic order of the incident faces.
3. **Order within a group.** The faces of each group occur around their common point in the same cyclic order as on the polyhedron, viewed from the exterior.
4. **Order in the plane.** At each point of the layout, distinct groups do not interleave. This applies even to groups coming from different vertices of the polyhedron.
5. **Point contacts.** Whenever two faces touch, their intersection consists of a single point at which the two copies of a common vertex coincide.
6. **Contact graph.** The graph with one node per face and one edge for every pair of touching faces is a tree.

For instance, two groups at the same vertex of the polyhedron may be placed at different points in the plane. Their order on the polyhedron still matters under restriction 2. Conversely, groups at different vertices may be placed at the same point, in which case restriction 4 applies.

Some choices give equivalent problems. For example, restriction 6 precludes three faces meeting at one point, as they would form a cycle in the contact graph. Hence restrictions 3 and 4 are then automatic. We show that [at most 34 cases](VertexDecision/DecisionClasses.lean) suffice to cover all 64 variants.

**The same reduction works for all 64 variants.** Given a system of polynomial equations and inequalities, we construct a single polyhedron. If the system has a real solution, the polyhedron admits a vertex unfolding satisfying all six restrictions at once. Otherwise, it admits none even if all six restrictions are dropped.

The polyhedra in our constructions can be nonconvex. Whether every convex polyhedron admits a vertex unfolding is a separate question.

[Geometric model](MODEL.md) · [Main theorems in Lean](Results.lean) · [Verification instructions](VERIFY.md) · [Citation](CITATION.cff)

## Proof strategy

### Why the polyhedron must come apart

For Theorem 1 we take a convex polyhedron with $2n+6$ faces and $4n+8$ vertices. We cut off its vertices, leaving a *core* with triangular openings. At each opening we attach a long hollow extension made of six faces.

In the plane the core may split into several connected groups of faces. **Each group can remain attached to at most two extensions.** Indeed, the diameter of a group is bounded by the sum of the diameters of its faces. We make the extensions so long and so wide at their points of attachment that three of them attached within this distance would overlap.

Even if we count each extension as a single piece, each group can reduce the number of pieces by at most one. Hence at least $(4n+8)-(2n+6)=2n+2$ pieces remain.

### How to prescribe the connections

For Theorem 2 we use the same idea to force certain faces to stay joined. We start with polygonal plates joined at pairs of corners by *pins*. The graph with one node per plate and one edge per pin is a tree.

We want to make the plates into faces of a polyhedron. The difficulty is that the faces added to close the surface might reconnect plates separated at a pin. Again we attach long extensions. We choose their number so that, by the counting argument above, all the additional core faces are needed to connect them. We make the gaps between extensions so narrow that only one designated plate can attach to the rest of the surface. The plates must therefore remain connected among themselves, so every pin is indispensable.

### How to simulate a rigid joint

We encode real numbers by the displacements of groups of plates. Comparing two successive displacements with a third gives addition. To impose $XY=1$, we use two bars with the same vertical displacement. Subtracting their squared lengths gives a difference of squares whose two factors we arrange to represent $X$ and $Y$. Together with the constant 1, these operations suffice by the [ETR-INV reduction of Abrahamsen, Adamaszek and Miltzow](https://research-portal.uu.nl/ws/files/145819294/3486220.pdf#page=16).

The main difficulty is that some pairs of plates must move as a rigid body. A single pin allows relative rotation. A second pin would violate the point contact condition, and an additional path between the plates would create a cycle.

We use two chains of plates to limit the rotation in opposite directions. Consider three consecutive plates and hold the middle one fixed. As the first plate turns, its tip traces a circular arc tangent to a side of the third plate. A small turn thus opens a gap proportional to the square of the angle. The third plate closes the gap by an amount proportional to its own angle of rotation. Hence the second turn is at most a constant times the square of the first.

**Repeating this squaring along the chains gives doubly exponential precision.** With only $O(m)$ plates we can limit the rotation to less than $2^{-2^m}$ radians.

But the equations must hold exactly. Why is any error tolerable? We prove that, if the equations have no solution, every placement must violate at least one of the required alignments by a certain minimum amount. This separation bound allows us to choose chains of polynomial length that force the error below that minimum.

Thus even an unfolding under the most permissive rules implies that the equations have a solution. Conversely, from a solution we construct an unfolding satisfying all six restrictions at once.

### From polyhedra to equations

For the reverse reduction we express congruence, disjointness of interiors, connectivity and cyclic orders by polynomial equations and inequalities.

One geometric simplification is worth mentioning. **If the graph of all contacts is a tree, we can reduce every segment contact to a single common vertex by an arbitrarily small change of the layout.** Removing one edge of the tree separates it into two branches. We turn one branch slightly about the shared vertex to open a gap along the segment. Since no other pair of faces in opposite branches touches, a sufficiently small turn creates no new contacts.

## Guide to the formal proof

[Results.lean](Results.lean) states [Theorem 1](Results.lean#L19) and [Theorem 2](Results.lean#L54). The [verification guide](VERIFY.md#guide-to-the-formal-proof) gives a more detailed index.

| Subject | Lean sources |
| --- | --- |
| Theorem 1 | [Two-extension bound](Flare/Obstruction.lean#L33), [family of polyhedra](IntegerFamily.lean#L41) |
| The 64 variants | [Six choices](VertexDecision/Variants.lean#L8), [removal of segment contacts](VertexDecision/TreeHingeDense.lean#L51), [equivalent variants](VertexDecision/DecisionClasses.lean#L27) |
| Encoding equations | [Tree of plates](VertexDecision/UniversalReference.lean#L40), [forced joins](VertexDecision/Shell.lean#L128) |
| Simulating a rigid joint | [Repeated squaring](VertexDecision/Narrow.lean#L28), [two chains](VertexDecision/TenJoint.lean#L152), [separation bound](VertexDecision/UniversalReferenceMachine.lean#L35) |
| Checking the input | [Binary encoding](VertexCanonical.lean), [geometry and topology](ValidCriterion.lean), [running time](ValidMachine.lean) |
| Theorem 2 | [Common reduction](VertexDecision/UniversalComplete.lean#L30), [reverse reduction](VertexDecision/UniversalTimeMembership.lean#L57), [completeness on all binary inputs](ValidGate.lean) |

## Verification and acknowledgments

The [offline archive](https://github.com/viglietta/vertex-unfolding/releases/download/proof/vertex-unfolding.zip) contains both proofs and their dependencies. The [verification guide](VERIFY.md) gives the commands for checking them. Lean verifies the polynomial running time of both reductions on deterministic one-tape Turing machines.

The running-time proofs use the model of computation and stack-machine simulation from [Robert D. Barish’s formalization](https://github.com/RBarish-UTokyo/Convex-Polyhedron-Edge-Unfolding-Complexity/tree/677dfa5392cb638bca0f3b88beebcb65cc6cf3a5).

[Contributions and sources](VERIFY.md#contributions-and-sources) · [Licenses](licenses/README.md)

The author used OpenAI Codex to formalize and check the proof.
