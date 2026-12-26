# Geometric model

**Giovanni Viglietta** · [Research announcement](README.md) · [Verification instructions](VERIFY.md)

## Polyhedra

A face is the convex hull of its vertices in three-dimensional space. Its boundary is a simple cycle of edges. We call a polygon *strictly convex* if every interior angle is smaller than 180°. In [Surface.lean](Flare/Surface.lean), each edge lies on a supporting line of the face, with all other vertices of the face strictly on the same side.

The intersection of two faces is the convex hull of their common vertices. [SectionsHull.lean](Flare/SectionsHull.lean) identifies the inductive definition of a convex hull in the proof with the usual convex hull. Distinct faces have at most two common vertices, and if they have two, these are the endpoints of a common edge. Two faces sharing an edge lie in distinct planes.

Every edge belongs to exactly two faces. The *link* of a vertex records the edges and faces incident to it. An edge and a face are consecutive in the link if the edge belongs to the face. Each member of the link has two neighbors, and the link is connected. Thus the faces form a single cycle around each vertex.

We use the combinatorial characterization of a polyhedral sphere. The surface is closed and connected, and its Euler characteristic is two. We also verify that the graph has at least four vertices and remains connected after deleting any two vertices.

[Sphere.lean](Flare/Sphere.lean) proves these conditions for every member of the family. The usual interpretation uses the classification of closed surfaces and Steinitz’s characterization of the graphs of convex polyhedra. The formal proof establishes the conditions above. It does not formalize the two general classification theorems.

## Unfoldings

In a *development* we give each face an isometric copy in the plane. We specify the images of its vertices, preserving all pairwise distances within the face, and take their planar convex hull. The interiors of any two such polygons must be disjoint. Their boundaries may touch.

We do not require a continuous collision-free motion from the original polyhedron to the planar arrangement.

We choose which connections between faces to retain. Two faces can remain connected if they have a common vertex and their copies of that vertex coincide. Keeping an entire common edge is a special case. A new contact between unrelated vertices does not join two pieces.

Two faces belong to the same piece if one can pass from one to the other through a chain of retained connections. The predicate `D.pieces k` in [Unfolding.lean](Flare/Unfolding.lean) means that the development $D$ has **at most** $k$ pieces. It assigns labels from a set of size $k$ to the faces and requires any two faces with the same label to be connected.

In [Theorem 1](Results.lean) each face may be reflected and branches may cross at vertices. We count every coincident pair of copies of a common vertex as a connection. This can only reduce the number of pieces.

An undirected connection is recorded in both directions. The formal relation may also be asymmetric, in which case faces with the same label must be mutually reachable. Allowing such relations leaves the minimum piece count unchanged. Adding the reverse of a retained pair is always permitted and preserves every existing path.

## The six choices in Theorem 2

The input specifies the integer coordinates of the vertices and, for each face, the indices of its vertices. Their order in this list is immaterial. [OpenTable](VertexDecision/OpenTable.lean) recovers adjacency from the lists. Two distinct vertices are adjacent exactly when they lie on two distinct common faces.

The six fields of [`Policy`](VertexDecision/Variants.lean) correspond in order to the six restrictions in the [announcement](README.md#the-64-variants-of-vertex-unfolding). Setting a field to true imposes that restriction.

At an original vertex $v$ the relation `j v` partitions the incident faces into groups. Membership in the same group requires the two copies of $v$ to coincide. The converse is optional. Taking the union of the joins over all vertices must connect all the faces.

### Orientation and cyclic orders

We orient the surface consistently. This chooses a direction around the boundary of every face, with opposite directions along each common edge. It also determines the cyclic order around each vertex. Reversing the orientation and reflecting the whole drawing leaves the question unchanged. [FrameInvariant](VertexDecision/FrameInvariant.lean) proves independence of this choice and of the starting points of the cyclic orders.

* **`faceUp`** requires the oriented boundary of each face to run counterclockwise in the drawing. The sign of the determinant of two edge vectors at one corner suffices to test this.
* **`surface`** forbids two distinct groups at $v$ from alternating in the original cyclic order. This test depends only on the chosen joins and the original surface.
* **`fan`** preserves the cyclic order within each group. For every three faces of the group, we compare their order around $v$ with the counterclockwise order of their sectors at the join in the plane. A ray pointing into each sector suffices to read this order.
* **`planar`** forbids two distinct groups at the same point of the plane from alternating around that point. The groups may correspond to the same original vertex or to different ones.

### Contacts

The last two restrictions apply to all contacts, including those between faces whose corners we did not choose to join. [ContactOptions](VertexDecision/ContactOptions.lean) defines them using the closed polygons occupied by the faces.

* **`points`** requires each nonempty intersection of two distinct faces to consist of a single point. That point must be the image on both faces of the same original vertex.
* **`tree`** requires the graph of all intersecting pairs to be a tree. When two faces intersect along a segment, this counts as one edge of the graph.

### Why 34 cases suffice

Fix the choice concerning reflections. If the contact graph must be a tree, only the choice of `surface` can further affect existence. Three faces meeting at a point would give a triangle in the graph, so `fan` and `planar` are automatic. The remaining implication uses geometry. By [perturbing a layout with a tree of contacts](VertexDecision/TreeHingeDense.lean), we can make all contacts single matching vertices while preserving the tree and the required orders. This leaves two cases.

If the tree condition is omitted, there are sixteen choices for the four remaining restrictions. Two give the same decision problem. When `points` is required and both `surface` and `fan` are omitted, all groups at any one point come from the same original vertex. We can [merge them](VertexDecision/MergeContacts.lean), so that `planar` is immaterial. This leaves at most fifteen cases.

Thus $2(2+15)=34$ cases suffice. [DecisionClasses](VertexDecision/DecisionClasses.lean) gives the correspondence. We make no claim that all 34 are distinct.

## Theorem 1. Why the extensions do not intersect

The horizontal sections of the initial polyhedron are rectangles. From one level to the next, one side length decreases and the other increases. Their rates of change are chosen so that every projected vertex is a vertex of the convex hull of the projection.

Consequently we can cut off each vertex with a vertical plane and keep the different openings in disjoint angular sectors about the vertical axis. A shear changes only the heights of the vertices. We choose it so that the three corners of every opening are at distinct heights.

Write $P,R,S$ for the corners of an opening in order of increasing height. Four rays start at $P,R,R,S$, respectively. They all point out of the cutting plane and remain in the same sector as the opening. Their vertical components alternate in sign. Place $A,C,E,G$ far out on the four rays, respectively.

The six faces of the extension, with their vertices listed in cyclic order, are

$$PRCA,\quad REC,\quad RSGE,\quad SPAG,\quad ACG,\quad CEG.$$

The two triangles at the far end share the edge $CG$. If we placed all four points in a plane parallel to the opening, these triangles would be coplanar. We therefore move $E$ a little farther along its ray, leaving $A,C,G$ in that plane. The formulas in [Sections.lean](Flare/Sections.lean) give the coordinates in a local affine frame. [Local.lean](Flare/Local.lean) places each extension at its opening, and [Separation.lean](Flare/Separation.lean) checks the intersections with the core and the other extensions.

## Theorem 1. Why three attachments force an overlap

Fix a positive number $B$ greater than the sum of the diameters of the core faces. Within any one connected group of core faces, two points of attachment are at distance at most $B$. Indeed, we can follow a chain of faces between them without visiting any face twice.

Consider a face of an extension at an attachment point $p$. It has two distant vertices $u$ and $v$ on rays whose vertical components have opposite signs. Stretching the polyhedron vertically makes the angle between the rays arbitrarily close to 180°. We then choose $B$ for the stretched core and extend the rays far enough that the angle at $p$ in the triangle $puv$ is greater than 150° and the line through $u$ and $v$ is farther than $100B$ from $p$. The choices work simultaneously at all openings.

Now place a disk of radius $19B$ inside the triangle, with its center on the angle bisector at distance $20B$ from $p$. Such a disk fits because the distances from the center to the two sides through $p$ exceed $20B\sin 75° > 19B$, and the third side is farther still.

Suppose three different extensions are attached to the same group of core faces. For each of the three disks, draw the vector from its point of attachment to its center. Translate the three vectors to a common origin. Two of them make an angle of at most 120°, so their tips are at distance at most $20\sqrt{3}B$. Restoring the original points of attachment can increase this distance by at most $B$. Since

$$(20\sqrt{3}+1)B < 38B,$$

the two disks overlap. So do the interiors of two distinct faces.

[Packing.lean](Flare/Packing.lean) proves this using squared distances. [Interior.lean](Flare/Interior.lean) verifies that a point strictly inside a nondegenerate triangle of face vertices lies in the ordinary interior of the planar polygon.

## Theorem 2. Why the prescribed corners coincide

In this construction the core contains polygonal plates, $q-2$ ordinary faces and two special faces called *walls*. We attach $q$ extensions. The extensions here have a different construction from the six-face extensions of Theorem 1.

We are interested in the positions of the corners in the plane. We may therefore count every coincidence of copies of a common vertex as a connection, whether or not the unfolding retains it. Adding these connections preserves connectivity.

Group the core faces by chains of such connections within the core. Contract each extension to a point. A group can join at most two of the $q$ points, so at least $q-1$ groups must join pairs of points. Only ordinary faces and walls can meet the extensions. Each wall can meet only one extension.

There are just enough faces. Each of the $q-2$ ordinary faces must belong to a separate group joining a pair of extensions. The two walls must belong to one further group joining the remaining pair.

Suppose some group containing an ordinary face also contains a plate. Then a plate in the group touches the ordinary face. The two extensions would confine that plate to a strip narrower than its minimum width. Hence all the plates belong to the group containing the walls. Only one of the plates can touch the walls, so the plates have to be connected among themselves.

The possible contacts between plates form a tree. Omitting even one edge of a tree disconnects it. Thus the two copies of each prescribed corner coincide. [Shell.lean](VertexDecision/Shell.lean) proves these equalities. The argument does not require the original unfolding to have selected every one of these coincidences as a connection.

[Count.lean](VertexDecision/Count.lean) and [Strip.lean](VertexDecision/Strip.lean) give the counting and width arguments. [DiskExtract.lean](VertexDecision/DiskExtract.lean) applies them to the constructed surface.

## Theorem 2. The reciprocal equation in the rigid array

Let $k>0$ be the common scale used for the variables $X,Y\in[1/2,2]$. Write $a$ and $b$ for the signed horizontal displacements of the bars. Use the addition tests to require $a+b=kX$ and $a-b=kY$. The ends of the bars are constrained by narrow openings and small plates, as shown in [Socket.lean](VertexDecision/Socket.lean) and [Bars.lean](VertexDecision/Bars.lean). The two bars have the same vertical displacement $100+t$. Their squared lengths impose

$$
a^2+(100+t)^2=100^2+k^2,\qquad b^2+(100+t)^2=100^2.
$$

Subtraction gives $XY=1$. Conversely, if $XY=1$, set

$$
a=k(X+Y)/2,\qquad b=k(X-Y)/2,\qquad t=\sqrt{100^2-b^2}-100.
$$

The construction uses $k$ small enough that the square root is real. It occurs in the planar placement. The two bar lengths themselves are realized in the input by the rational vectors $(k,100)$ and $(0,100)$, before clearing denominators.

[UniversalBarSocket](VertexDecision/UniversalBarSocket.lean) and [UniversalSupplyBarAct](VertexDecision/UniversalSupplyBarAct.lean) treat the two directions of the bar construction. [UniversalReference](VertexDecision/UniversalReference.lean) establishes the equivalence for the entire array with rigid connections. [UniversalReferenceMachine](VertexDecision/UniversalReferenceMachine.lean) gives the tolerance used to replace these rigid connections by chains of plates.

[Research announcement](README.md) · [Verification instructions](VERIFY.md)
