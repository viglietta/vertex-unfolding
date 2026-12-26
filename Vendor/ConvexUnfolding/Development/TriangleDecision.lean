module

public import ConvexUnfolding.Development.TriangleSemantics
public import ConvexUnfolding.Development.LinearFeasibility

/-!
# A complete exact triangle-interior intersection decision

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Six strict oriented-edge inequalities are translated to affine constraints.
The executable Fourier–Motzkin checker is proved equivalent to the existence
of a point with positive barycentric coordinates in both triangles. Its
negation therefore decides interior disjointness, allowing boundary contact.
The proof is over genuine ordered fields and specializes to actual `Rat`.
-/

@[expose] public section

namespace ConvexUnfolding.TriangleDecision

open Lean.Grind Std TriangleSemantics LinearFeasibility

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The affine coefficients of one oriented-edge determinant. -/
def edge (u v : Point K) : Two K :=
  ⟨u.2-v.2, v.1-u.1, (v.2-u.2)*u.1-(v.1-u.1)*u.2⟩

/-- The coefficient expression equals the geometric orientation determinant. -/
theorem eval_edge (u v p : Point K) : eval2 (edge u v) p.1 p.2 = orient u v p := by
  unfold eval2 edge orient
  grind

/-- The six strict inward edge constraints for a pair of triangles. -/
def constraints (s t : Triangle K) : List (Two K) :=
  [edge s.a s.b, edge s.b s.c, edge s.c s.a,
   edge t.a t.b, edge t.b t.c, edge t.c t.a]

/-- The emitted affine list agrees with the two geometric strict-edge predicates. -/
theorem constraints_at_point (s t : Triangle K) (p : Point K) :
    (∀ q ∈ constraints s t, 0<eval2 q p.1 p.2) ↔ StrictEdges s p ∧ StrictEdges t p := by
  simp [constraints, eval_edge, StrictEdges, and_assoc]

/-- The affine system has a solution exactly when the two semantic interiors intersect. -/
theorem feasible_iff_common_interior (s t : Triangle K)
    (hs : Counterclockwise s) (ht : Counterclockwise t) :
    Feasible2 (constraints s t) ↔ ∃ p : Point K, Interior s p ∧ Interior t p := by
  constructor
  · intro ⟨x, y, h⟩
    obtain ⟨hsp, htp⟩ := (constraints_at_point s t (x,y)).mp h
    exact ⟨(x,y), (interior_iff_strictEdges s (x,y) hs).mpr hsp,
      (interior_iff_strictEdges t (x,y) ht).mpr htp⟩
  · intro ⟨p, hsp, htp⟩
    refine ⟨p.1, p.2, (constraints_at_point s t p).mpr ?_⟩
    exact ⟨(interior_iff_strictEdges s p hs).mp hsp,
      (interior_iff_strictEdges t p ht).mp htp⟩

variable [DecidableLT K] [DecidableEq K]

/-- Orientation is decidable whenever strict order in the field is decidable. -/
instance counterclockwiseDecidable (t : Triangle K) : Decidable (Counterclockwise t) :=
  inferInstanceAs (Decidable (0 < orient t.a t.b t.c))

/-- A computable exact strict-interior intersection test. -/
def intersects (s t : Triangle K) : Bool := check2 (constraints s t)

/-- The intersection test is correct in both directions for nondegenerate CCW triangles. -/
theorem intersects_correct (s t : Triangle K)
    (hs : Counterclockwise s) (ht : Counterclockwise t) :
    intersects s t = true ↔ ∃ p : Point K, Interior s p ∧ Interior t p :=
  (check2_correct (constraints s t)).trans (feasible_iff_common_interior s t hs ht)

/-- The exact interior-disjointness test; boundary contact is allowed. -/
def disjoint (s t : Triangle K) : Bool := !(intersects s t)

/-- Complete semantic correctness of the executable disjointness test. -/
theorem disjoint_correct (s t : Triangle K)
    (hs : Counterclockwise s) (ht : Counterclockwise t) :
    disjoint s t = true ↔ InteriorsDisjoint s t := by
  constructor
  · intro h p hp
    have hx := (intersects_correct s t hs ht).mpr ⟨p, hp⟩
    simp [disjoint, hx] at h
  · intro h
    have hn : intersects s t ≠ true := by
      intro hx
      obtain ⟨p, hp⟩ := (intersects_correct s t hs ht).mp hx
      exact h p hp
    cases hx : intersects s t <;> simp_all [disjoint]

/-- A total checked predicate includes the two nondegenerate orientation tests. -/
def validDisjoint (s t : Triangle K) : Bool :=
  decide (Counterclockwise s ∧ Counterclockwise t) && disjoint s t

/-- The total checker rejects invalid orientations and exactly decides valid nonintersection. -/
theorem validDisjoint_correct (s t : Triangle K) :
    validDisjoint s t = true ↔
      Counterclockwise s ∧ Counterclockwise t ∧ InteriorsDisjoint s t := by
  by_cases hs : Counterclockwise s
  · by_cases ht : Counterclockwise t
    · simp [validDisjoint, hs, ht, disjoint_correct s t hs ht]
    · simp [validDisjoint, hs, ht]
  · simp [validDisjoint, hs]

/-- Every earlier eighteen-atom edge certificate is accepted by this complete checker. -/
theorem edge_certificate_accepted (s t : Triangle K)
    (hs : Counterclockwise s) (ht : Counterclockwise t)
    (hsep : EdgeSeparated s t) : validDisjoint s t = true := by
  apply (validDisjoint_correct s t).mpr
  exact ⟨hs, ht, edgeSeparated_implies_interiorsDisjoint s t hs ht hsep⟩

end ConvexUnfolding.TriangleDecision
