module

public import ConvexUnfolding.Development.TriangleDecision
public import Init.Grind.FieldNormNum

/-!
# Rational triangle certificates over every ordered field

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The canonical map is the actual rational numerator divided by its positive
denominator in the target field. Its arithmetic and order preservation imply
that finite strict affine elimination has the same answer over Rat and over
any ordered field. No rational-density assumption or geometric oracle is used.
-/

@[expose] public section

namespace ConvexUnfolding.RationalTriangleTransfer

open Lean.Grind Std TriangleSemantics LinearFeasibility TriangleDecision

attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The canonical embedding of an actual rational into an ordered field. -/
abbrev embed (q : Rat) : K := Field.NormNum.ofRat q

/-- The canonical rational embedding preserves zero. -/
theorem embed_zero : embed (K:=K) 0 = 0 := (Field.NormNum.ofNat_eq 0).symm

/-- The canonical rational embedding preserves addition. -/
theorem embed_add (a b : Rat) : embed (K:=K) (a+b) = embed a + embed b :=
  Field.NormNum.ofRat_add a b

/-- The canonical rational embedding preserves subtraction. -/
theorem embed_sub (a b : Rat) : embed (K:=K) (a-b) = embed a - embed b :=
  Field.NormNum.ofRat_sub a b

/-- The canonical rational embedding preserves multiplication. -/
theorem embed_mul (a b : Rat) : embed (K:=K) (a*b) = embed a * embed b :=
  Field.NormNum.ofRat_mul a b

/-- The canonical rational embedding preserves strict positivity in both directions. -/
theorem embed_positive (q : Rat) : 0 < embed (K:=K) q ↔ 0 < q := by
  have hd : 0 < (q.den : K) := OrderedRing.pos_natCast_of_pos q.den q.den_pos
  have hi : (0 : K) < (q.num : K) ↔ 0 < q.num := by
    constructor
    · intro h
      exact OrderedRing.lt_of_intCast_lt_intCast 0 q.num (by simpa [Ring.intCast_zero] using h)
    · exact OrderedRing.pos_intCast_of_pos q.num
  have hq : 0 < q ↔ (0 : Int) < q.num := by simp [Rat.lt_iff]
  change 0 < (q.num : K)/(q.den : K) ↔ 0 < q
  rw [Field.div_eq_mul_inv]
  have hdiv := Field.IsOrdered.lt_mul_inv_iff_mul_lt (0 : K) (q.num : K) hd
  have he : 0 < (q.num : K)*(q.den : K)⁻¹ ↔ 0 < (q.num : K) := by
    simpa [Semiring.zero_mul] using hdiv
  exact he.trans (hi.trans hq.symm)

/-- Subtraction expresses strict order in any ordered field. -/
theorem field_lt_sub (a b : K) : a < b ↔ 0 < b-a := by grind

/-- The rational embedding preserves and reflects strict order. -/
theorem embed_lt (a b : Rat) : embed (K:=K) a < embed b ↔ a < b := by
  rw [field_lt_sub, ← embed_sub, embed_positive, ← Rat.lt_iff_sub_pos]

/-- The rational embedding preserves and reflects equality with zero. -/
theorem embed_eq_zero (q : Rat) : embed (K:=K) q = 0 ↔ q=0 := by
  constructor
  · intro h
    rcases LinearOrder.trichotomy q 0 with hn | hz | hp
    · have hh := (embed_lt (K:=K) q 0).mpr hn
      rw [embed_zero, h] at hh
      grind
    · exact hz
    · have hh := (embed_positive (K:=K) q).mpr hp
      rw [h] at hh
      grind
  · intro h
    rw [h, embed_zero]

/-- The rational embedding preserves and reflects negativity. -/
theorem embed_negative (q : Rat) : embed (K:=K) q < 0 ↔ q<0 := by
  simpa only [embed_zero] using embed_lt (K:=K) q 0

/-- Embed every coefficient of a one-variable affine constraint. -/
def liftOne (q : LinearFeasibility.One Rat) : LinearFeasibility.One K := ⟨embed q.a, embed q.c⟩

/-- Embed every coefficient of a two-variable affine constraint. -/
def liftTwo (q : Two Rat) : Two K := ⟨embed q.a, embed q.b, embed q.c⟩

/-- Embed both coordinates of a rational planar point. -/
def liftPoint (p : Point Rat) : Point K := (embed p.1, embed p.2)

/-- Embed all three rational triangle corners. -/
def liftTriangle (t : Triangle Rat) : Triangle K :=
  ⟨liftPoint t.a, liftPoint t.b, liftPoint t.c⟩

/-- Projection commutes with the canonical rational embedding. -/
theorem project_lift (q : Two Rat) : project (liftTwo (K:=K) q) = liftOne (project q) := rfl

/-- Cross-multiplied constraint pairs commute with the canonical rational embedding. -/
theorem combine_lift (p n : Two Rat) :
    combine (liftTwo (K:=K) p) (liftTwo n) = liftOne (combine p n) := by
  simp [combine, liftTwo, liftOne, embed_sub, embed_mul]

variable [DecidableLT K] [DecidableEq K]

/-- The one-variable Boolean checker is invariant under canonical rational embedding. -/
theorem check1_lift (qs : List (LinearFeasibility.One Rat)) :
    check1 (qs.map (liftOne (K:=K))) = check1 qs := by
  simp only [check1, List.all_map, Function.comp_def, liftOne,
    ← embed_mul, ← embed_sub, embed_positive, embed_negative, embed_eq_zero]

/-- The generated elimination list commutes with canonical rational embedding. -/
theorem eliminate_lift (qs : List (Two Rat)) :
    eliminate (qs.map (liftTwo (K:=K))) = (eliminate qs).map liftOne := by
  simp only [eliminate, List.filter_map, Function.comp_def, liftTwo,
    embed_eq_zero, embed_positive, embed_negative,
    List.map_map, List.map_append, List.map_flatMap, List.flatMap_map]
  congr 1
  apply congrArg (fun f : Two Rat → List (LinearFeasibility.One K) =>
    (qs.filter fun p => decide (0<p.a)).flatMap f)
  funext p
  apply List.map_congr_left
  intro n hn
  exact combine_lift p n

/-- The full affine feasibility decision has the same answer over Rat and the target field. -/
theorem check2_lift (qs : List (Two Rat)) :
    check2 (qs.map (liftTwo (K:=K))) = check2 qs := by
  unfold check2
  rw [eliminate_lift, check1_lift]

/-- Semantic affine feasibility of rational coefficients does not change on field extension. -/
theorem feasible2_lift (qs : List (Two Rat)) :
    Feasible2 (qs.map (liftTwo (K:=K))) ↔ Feasible2 qs := by
  rw [← check2_correct, check2_lift, check2_correct]

/-- Signed triangle area commutes with canonical rational embedding. -/
theorem orient_lift (a b c : Point Rat) :
    orient (liftPoint (K:=K) a) (liftPoint b) (liftPoint c) = embed (orient a b c) := by
  simp [orient, liftPoint, embed_sub, embed_mul]

/-- The triangle orientation predicate is preserved and reflected. -/
theorem counterclockwise_lift (t : Triangle Rat) :
    Counterclockwise (liftTriangle (K:=K) t) ↔ Counterclockwise t := by
  simp only [Counterclockwise, liftTriangle, orient_lift, embed_positive]

/-- Oriented edge coefficients commute with canonical rational embedding. -/
theorem edge_lift (a b : Point Rat) :
    edge (liftPoint (K:=K) a) (liftPoint b) = liftTwo (edge a b) := by
  simp [edge, liftPoint, liftTwo, embed_sub, embed_mul]

/-- The six emitted constraints commute with canonical rational embedding. -/
theorem constraints_lift (s t : Triangle Rat) :
    constraints (liftTriangle (K:=K) s) (liftTriangle t) =
      (constraints s t).map liftTwo := by
  simp only [constraints, liftTriangle, edge_lift, List.map_cons, List.map_nil]

/-- Interior-intersection decisions for rational triangles are invariant under field extension. -/
theorem intersects_lift (s t : Triangle Rat) :
    intersects (liftTriangle (K:=K) s) (liftTriangle t) = intersects s t := by
  unfold intersects
  rw [constraints_lift, check2_lift]

/-- Interior-disjointness decisions for rational triangles are invariant under field extension. -/
theorem disjoint_lift (s t : Triangle Rat) :
    disjoint (liftTriangle (K:=K) s) (liftTriangle t) = disjoint s t := by
  unfold disjoint
  rw [intersects_lift]

/-- The total rational checker has the same answer in every ordered field. -/
theorem validDisjoint_lift (s t : Triangle Rat) :
    validDisjoint (liftTriangle (K:=K) s) (liftTriangle t) = validDisjoint s t := by
  unfold validDisjoint
  rw [disjoint_lift]
  simp only [counterclockwise_lift]

omit [DecidableLT K] [DecidableEq K] in
/-- A computed rational certificate exactly decides semantic nonintersection
of the rational corners interpreted in any ordered field. -/
theorem rational_certificate_over_field (s t : Triangle Rat) :
    validDisjoint s t = true ↔
      Counterclockwise (liftTriangle (K:=K) s) ∧ Counterclockwise (liftTriangle (K:=K) t) ∧
        InteriorsDisjoint (liftTriangle (K:=K) s) (liftTriangle t) := by
  classical
  rw [← validDisjoint_lift (K:=K), validDisjoint_correct]

end ConvexUnfolding.RationalTriangleTransfer
