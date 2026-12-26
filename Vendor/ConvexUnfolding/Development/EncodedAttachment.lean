module

public import ConvexUnfolding.Development.FieldExtensionCertificate
public import ConvexUnfolding.Development.RationalPlacementBounds
public import ConvexUnfolding.Development.IntegerFeasibility

/-!
# Exact common-denominator attachment semantics and size bounds

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The earlier integer attachment is interpreted as actual rational geometry.
Its stored denominator and six signed numerators have a proved linear binary
exponent bound along a path. No machine-time claim is introduced.
-/

@[expose] public section

namespace ConvexUnfolding.EncodedAttachment

open Lean.Grind Std TriangleSemantics PlaneRigidity RationalTreeDevelopment RationalArea

attribute [local instance] Semiring.natCast Ring.intCast

/-- Decode one point from its two integer numerators and positive common denominator. -/
def decodePoint (t : RationalTriangle) (i : Fin 3) : Point Rat :=
  ((t.numerator i).1/t.denominator, (t.numerator i).2/t.denominator)

/-- Decode the stored corners as the actual semantic rational triangle. -/
def decodeTriangle (t : RationalTriangle) : Triangle Rat :=
  ⟨decodePoint t 0, decodePoint t 1, decodePoint t 2⟩

/-- Exact rational parallel attachment coefficient. -/
def coefficientParallel (c : Coefficients) : Rat := c.parallel/c.denominator

/-- Exact rational signed perpendicular attachment coefficient. -/
def coefficientPerpendicular (c : Coefficients) : Rat := c.perpendicular/c.denominator

/-- The geometric triangle attachment, expressed solely with actual Rat coordinates. -/
def semanticAttach (c : Coefficients) (t : Triangle Rat) (i j : Fin 3) : Triangle Rat :=
  let a := corner t i
  let b := corner t j
  ⟨a,b,add a (hinge (sub b a) (coefficientParallel c) (coefficientPerpendicular c))⟩

/-- Every index of the stored three-corner representation is literal 0, 1 or 2. -/
theorem fin3_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

/-- Selecting a corner agrees exactly with decoding its stored numerator pair. -/
theorem corner_decode (t : RationalTriangle) (i : Fin 3) :
    corner (decodeTriangle t) i=decodePoint t i := by
  rcases fin3_cases i with rfl | rfl | rfl <;> rfl

/-- Positive integer denominators remain nonzero in Rat. -/
theorem denominator_ne_zero (d : Nat) (hd : 0<d) : (d : Rat)≠0 := by
  have hp : (0 : Rat)<(d : Rat) := OrderedRing.pos_natCast_of_pos d hd
  grind

/-- The numerator update implements the literal rational affine combination. -/
theorem affineScalar_decode (D Q : Nat) (hD : 0<D) (hQ : 0<Q)
    (a b x₀ x₁ y₀ y₁ : Int) :
    (affineScalar Q a b x₀ x₁ y₀ y₁ : Rat)/(D*Q : Nat)=
      (x₀ : Rat)/D + ((a : Rat)/Q)*((x₁ : Rat)/D-(x₀ : Rat)/D)+
        ((b : Rat)/Q)*((y₁ : Rat)/D-(y₀ : Rat)/D) := by
  have hd := denominator_ne_zero D hD
  have hq := denominator_ne_zero Q hQ
  simp only [affineScalar, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_sub,
    Rat.intCast_natCast, Rat.natCast_mul]
  grind

/-- Scaling an integer numerator and its positive denominator preserves its value. -/
theorem scaled_int_decode (D Q : Nat) (hD : 0<D) (hQ : 0<Q) (x : Int) :
    (((Q : Int)*x : Int) : Rat)/(D*Q : Nat)=(x : Rat)/D := by
  have hd := denominator_ne_zero D hD
  have hq := denominator_ne_zero Q hQ
  simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.natCast_mul]
  grind

/-- Integer attachment decodes exactly to geometric hinge attachment. All
three stored corners are covered, including the signed quarter-turn term. -/
theorem decode_attach (c : Coefficients) (t : RationalTriangle) (i j : Fin 3) :
    decodeTriangle (attach c t i j)=semanticAttach c (decodeTriangle t) i j := by
  have hd := denominator_ne_zero t.denominator t.denominator_positive
  have hq := denominator_ne_zero c.denominator c.denominator_positive
  have hx := affineScalar_decode t.denominator c.denominator
    t.denominator_positive c.denominator_positive c.parallel (-c.perpendicular)
    (t.numerator i).1 (t.numerator j).1 (t.numerator i).2 (t.numerator j).2
  have hy := affineScalar_decode t.denominator c.denominator
    t.denominator_positive c.denominator_positive c.parallel c.perpendicular
    (t.numerator i).2 (t.numerator j).2 (t.numerator i).1 (t.numerator j).1
  unfold semanticAttach
  rw [corner_decode,corner_decode]
  change Triangle.mk _ _ _=Triangle.mk _ _ _
  congr 1
  · exact Prod.ext
      (scaled_int_decode t.denominator c.denominator t.denominator_positive
        c.denominator_positive (t.numerator i).1)
      (scaled_int_decode t.denominator c.denominator t.denominator_positive
        c.denominator_positive (t.numerator i).2)
  · exact Prod.ext
      (scaled_int_decode t.denominator c.denominator t.denominator_positive
        c.denominator_positive (t.numerator j).1)
      (scaled_int_decode t.denominator c.denominator t.denominator_positive
        c.denominator_positive (t.numerator j).2)
  · apply Prod.ext
    · change (affineScalar c.denominator c.parallel (-c.perpendicular)
        (t.numerator i).1 (t.numerator j).1 (t.numerator i).2 (t.numerator j).2 : Rat)/
          (t.denominator*c.denominator : Nat) = _
      rw [hx]
      simp only [decodePoint,add,hinge,sub,coefficientParallel,coefficientPerpendicular,
        Rat.intCast_neg]
      clear hx hy hd hq
      grind
    · change (affineScalar c.denominator c.parallel c.perpendicular
        (t.numerator i).2 (t.numerator j).2 (t.numerator i).1 (t.numerator j).1 : Rat)/
          (t.denominator*c.denominator : Nat) = _
      rw [hy]
      simp only [decodePoint,add,hinge,sub,coefficientParallel,coefficientPerpendicular]
      clear hx hy hd hq
      grind

/-- Develop the same stored attachment path by actual rational geometric operations. -/
def semanticAlong (t : Triangle Rat) : List Attachment → Triangle Rat
  | [] => t
  | step::rest => semanticAlong
      (semanticAttach step.coefficients t step.first step.second) rest

/-- The concrete integer path algorithm computes exactly the geometric path development. -/
theorem decode_developAlong (t : RationalTriangle) (steps : List Attachment) :
    decodeTriangle (developAlong t steps)=semanticAlong (decodeTriangle t) steps := by
  induction steps generalizing t with
  | nil => rfl
  | cons step steps ih =>
      rw [developAlong,ih,decode_attach]
      rfl

/-- A common denominator encoding of any two actual rational coefficients. -/
def coefficientsOfRats (a b : Rat) : Coefficients where
  denominator := a.den*b.den
  denominator_positive := Nat.mul_pos a.den_pos b.den_pos
  parallel := a.num*(b.den : Int)
  perpendicular := b.num*(a.den : Int)

/-- The two encoded coefficient values are exactly the original rational pair. -/
theorem coefficientsOfRats_values (a b : Rat) :
    coefficientParallel (coefficientsOfRats a b)=a ∧
    coefficientPerpendicular (coefficientsOfRats a b)=b := by
  have ha := denominator_ne_zero a.den a.den_pos
  have hb := denominator_ne_zero b.den b.den_pos
  have hva : (a.num : Rat)/a.den=a := embed_self a
  have hvb : (b.num : Rat)/b.den=b := embed_self b
  simp only [coefficientParallel,coefficientPerpendicular,coefficientsOfRats,
    Rat.intCast_mul,Rat.intCast_natCast,Rat.natCast_mul]
  constructor <;> grind

/-- Multiplying the two positive denominators bounds all three encoded integers
by the square of a common numerator/denominator magnitude bound. -/
theorem coefficientsOfRats_bounded (a b : Rat) (H : Nat)
    (han : a.num.natAbs≤H) (had : a.den≤H)
    (hbn : b.num.natAbs≤H) (hbd : b.den≤H) :
    (coefficientsOfRats a b).Bounded (H*H) := by
  refine ⟨Nat.mul_le_mul had hbd,?_,?_⟩
  · simpa only [coefficientsOfRats,Int.natAbs_mul,Int.natAbs_natCast] using Nat.mul_le_mul han hbd
  · simpa only [coefficientsOfRats,Int.natAbs_mul,Int.natAbs_natCast] using Nat.mul_le_mul hbn had

/-- The semantic path development has an explicit integer encoding whose
numerators and denominator satisfy the inherited linear binary-exponent bound. -/
theorem semantic_development_encoded_bound {H M B R : Nat} {t : RationalTriangle}
    {steps : List Attachment} (ht : t.Bounded M)
    (hs : ∀step∈steps, step.coefficients.Bounded H)
    (hH : H≤2^B) (hM : M≤2^R) :
    ∃ out : RationalTriangle, decodeTriangle out=semanticAlong (decodeTriangle t) steps ∧
      out.Bounded (2^(R+(B+3)*steps.length)) :=
  ⟨developAlong t steps,decode_developAlong t steps,developAlong_binary_bound ht hs hH hM⟩

/-- Coefficients whose four rational numerator/denominator magnitudes have
binary exponent at most `B` have an encoding with exponent at most `2B`. -/
theorem coefficientsOfRats_binary_bound (a b : Rat) (B : Nat)
    (han : a.num.natAbs≤2^B) (had : a.den≤2^B)
    (hbn : b.num.natAbs≤2^B) (hbd : b.den≤2^B) :
    (coefficientsOfRats a b).Bounded (2^(B+B)) := by
  simpa only [Nat.pow_add] using coefficientsOfRats_bounded a b (2^B) han had hbn hbd

/-- The inherited size bound is an explicit bound on the usual binary magnitude
length of the stored denominator and each signed coordinate numerator.
A sign, if stored separately, needs at most one additional bit. -/
theorem developAlong_magnitude_bits {H M B R : Nat} {t : RationalTriangle}
    {steps : List Attachment} (ht : t.Bounded M)
    (hs : ∀step∈steps, step.coefficients.Bounded H)
    (hH : H≤2^B) (hM : M≤2^R) :
    let out := developAlong t steps
    IntegerFeasibility.magnitudeBits (out.denominator : Int)≤R+(B+3)*steps.length+1 ∧
      ∀i, IntegerFeasibility.magnitudeBits (out.numerator i).1≤R+(B+3)*steps.length+1 ∧
        IntegerFeasibility.magnitudeBits (out.numerator i).2≤R+(B+3)*steps.length+1 := by
  dsimp only
  have h := developAlong_binary_bound ht hs hH hM
  refine ⟨IntegerFeasibility.magnitudeBits_of_bound _ _ ?_,?_⟩
  · simpa only [Int.natAbs_natCast] using h.1
  · intro i
    exact ⟨IntegerFeasibility.magnitudeBits_of_bound _ _ (h.2 i).1,
      IntegerFeasibility.magnitudeBits_of_bound _ _ (h.2 i).2⟩

/-- The decoded output has both the proved geometric meaning and the actual
common integer representation whose bit length is bounded above. -/
theorem semantic_development_encoded_bits {H M B R : Nat} {t : RationalTriangle}
    {steps : List Attachment} (ht : t.Bounded M)
    (hs : ∀step∈steps, step.coefficients.Bounded H)
    (hH : H≤2^B) (hM : M≤2^R) :
    ∃out : RationalTriangle, decodeTriangle out=semanticAlong (decodeTriangle t) steps ∧
      IntegerFeasibility.magnitudeBits (out.denominator : Int)≤R+(B+3)*steps.length+1 ∧
      ∀i, IntegerFeasibility.magnitudeBits (out.numerator i).1≤R+(B+3)*steps.length+1 ∧
        IntegerFeasibility.magnitudeBits (out.numerator i).2≤R+(B+3)*steps.length+1 :=
  ⟨developAlong t steps,decode_developAlong t steps,developAlong_magnitude_bits ht hs hH hM⟩

/-- Reorder stored corners without changing any integer numerator or denominator.
For a permutation this restores any original face labels after hinge attachment. -/
def reorderEncoded (t : RationalTriangle) (order : Fin 3 → Fin 3) : RationalTriangle where
  denominator := t.denominator
  denominator_positive := t.denominator_positive
  numerator i := t.numerator (order i)

/-- Apply the same corner order directly to the semantic rational triangle. -/
def reorderSemantic (t : Triangle Rat) (order : Fin 3 → Fin 3) : Triangle Rat :=
  ⟨corner t (order 0),corner t (order 1),corner t (order 2)⟩

/-- Integer corner reordering has exactly its literal geometric meaning. -/
theorem decode_reorder (t : RationalTriangle) (order : Fin 3 → Fin 3) :
    decodeTriangle (reorderEncoded t order)=reorderSemantic (decodeTriangle t) order := by
  simp only [reorderSemantic,corner_decode]
  rfl

/-- Corner reordering costs no growth in any stored magnitude bound. -/
theorem reorderEncoded_bounded {t : RationalTriangle} {M : Nat}
    (h : t.Bounded M) (order : Fin 3 → Fin 3) :
    (reorderEncoded t order).Bounded M := ⟨h.1,fun i => h.2 (order i)⟩

/-- A path output can be put in the original spatial face's corner order without
altering the proven binary exponent bound. -/
theorem restored_semantic_development_bound {H M B R : Nat} {t : RationalTriangle}
    {steps : List Attachment} (ht : t.Bounded M)
    (hs : ∀step∈steps, step.coefficients.Bounded H)
    (hH : H≤2^B) (hM : M≤2^R) (order : Fin 3 → Fin 3) :
    ∃out : RationalTriangle,
      decodeTriangle out=reorderSemantic (semanticAlong (decodeTriangle t) steps) order ∧
      out.Bounded (2^(R+(B+3)*steps.length)) := by
  refine ⟨reorderEncoded (developAlong t steps) order,?_,
    reorderEncoded_bounded (developAlong_binary_bound ht hs hH hM) order⟩
  rw [decode_reorder,decode_developAlong]

end ConvexUnfolding.EncodedAttachment
