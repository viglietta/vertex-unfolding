module

public import ConvexUnfolding.Development.RationalHeight

/-!
# Explicit common-denominator encodings of rational triangle roots

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
-/

@[expose] public section

namespace ConvexUnfolding.RootEncoding

open Lean.Grind Std TriangleSemantics RationalTreeDevelopment RationalArea
  EncodedAttachment RationalHeight

attribute [local instance] Semiring.natCast Ring.intCast

/-- Combine three denominator-encoded coordinate pairs under one positive denominator. -/
def encodeThree (a b c : Coefficients) : RationalTriangle where
  denominator := a.denominator*b.denominator*c.denominator
  denominator_positive := Nat.mul_pos (Nat.mul_pos a.denominator_positive b.denominator_positive)
    c.denominator_positive
  numerator i :=
    if i.val=0 then
      ((b.denominator : Int)*c.denominator*a.parallel,
       (b.denominator : Int)*c.denominator*a.perpendicular)
    else if i.val=1 then
      ((a.denominator : Int)*c.denominator*b.parallel,
       (a.denominator : Int)*c.denominator*b.perpendicular)
    else
      ((a.denominator : Int)*b.denominator*c.parallel,
       (a.denominator : Int)*b.denominator*c.perpendicular)

/-- Exact decoding of the common root denominator. -/
theorem decode_encodeThree (a b c : Coefficients) :
    decodeTriangle (encodeThree a b c)=
      ⟨(coefficientParallel a,coefficientPerpendicular a),
       (coefficientParallel b,coefficientPerpendicular b),
       (coefficientParallel c,coefficientPerpendicular c)⟩ := by
  have ha (x : Int) := scaled_int_decode a.denominator (b.denominator*c.denominator)
    a.denominator_positive (Nat.mul_pos b.denominator_positive c.denominator_positive) x
  have hb (x : Int) := scaled_int_decode b.denominator (a.denominator*c.denominator)
    b.denominator_positive (Nat.mul_pos a.denominator_positive c.denominator_positive) x
  have hc (x : Int) := scaled_int_decode c.denominator (a.denominator*b.denominator)
    c.denominator_positive (Nat.mul_pos a.denominator_positive b.denominator_positive) x
  change Triangle.mk _ _ _=Triangle.mk _ _ _
  congr 1
  · apply Prod.ext
    · simpa [decodePoint,encodeThree,coefficientParallel,Int.natCast_mul,
        Nat.mul_assoc] using ha a.parallel
    · simpa [decodePoint,encodeThree,coefficientPerpendicular,Int.natCast_mul,
        Nat.mul_assoc] using ha a.perpendicular
  · apply Prod.ext
    · simpa [decodePoint,encodeThree,coefficientParallel,Int.natCast_mul,
        Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hb b.parallel
    · simpa [decodePoint,encodeThree,coefficientPerpendicular,Int.natCast_mul,
        Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hb b.perpendicular
  · apply Prod.ext
    · simpa [decodePoint,encodeThree,coefficientParallel,Int.natCast_mul,
        Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hc c.parallel
    · simpa [decodePoint,encodeThree,coefficientPerpendicular,Int.natCast_mul,
        Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hc c.perpendicular

/-- Combining three coefficient pairs multiplies their common height bound three times. -/
theorem encodeThree_bounded {H : Nat} {a b c : Coefficients}
    (ha : a.Bounded H) (hb : b.Bounded H) (hc : c.Bounded H) :
    (encodeThree a b c).Bounded (H*H*H) := by
  refine ⟨Nat.mul_le_mul (Nat.mul_le_mul ha.1 hb.1) hc.1,?_⟩
  intro i
  rcases fin3_cases i with rfl | rfl | rfl
  · exact ⟨by simpa [encodeThree,Int.natAbs_mul,Int.natAbs_natCast] using
      Nat.mul_le_mul (Nat.mul_le_mul hb.1 hc.1) ha.2.1,
      by simpa [encodeThree,Int.natAbs_mul,Int.natAbs_natCast] using
      Nat.mul_le_mul (Nat.mul_le_mul hb.1 hc.1) ha.2.2⟩
  · exact ⟨by simpa [encodeThree,Int.natAbs_mul,Int.natAbs_natCast] using
      Nat.mul_le_mul (Nat.mul_le_mul ha.1 hc.1) hb.2.1,
      by simpa [encodeThree,Int.natAbs_mul,Int.natAbs_natCast] using
      Nat.mul_le_mul (Nat.mul_le_mul ha.1 hc.1) hb.2.2⟩
  · exact ⟨by simpa [encodeThree,Int.natAbs_mul,Int.natAbs_natCast] using
      Nat.mul_le_mul (Nat.mul_le_mul ha.1 hb.1) hc.2.1,
      by simpa [encodeThree,Int.natAbs_mul,Int.natAbs_natCast] using
      Nat.mul_le_mul (Nat.mul_le_mul ha.1 hb.1) hc.2.2⟩

/-- Encode every rational triangle literally, by the product of its six coordinate denominators. -/
def encodeTriangle (q : Triangle Rat) : RationalTriangle :=
  encodeThree (coefficientsOfRats q.a.1 q.a.2) (coefficientsOfRats q.b.1 q.b.2)
    (coefficientsOfRats q.c.1 q.c.2)

/-- The explicit encoding always decodes to the original rational triangle. -/
theorem decode_encodeTriangle (q : Triangle Rat) : decodeTriangle (encodeTriangle q)=q := by
  rw [encodeTriangle,decode_encodeThree]
  rw [(coefficientsOfRats_values q.a.1 q.a.2).1,(coefficientsOfRats_values q.a.1 q.a.2).2,
    (coefficientsOfRats_values q.b.1 q.b.2).1,(coefficientsOfRats_values q.b.1 q.b.2).2,
    (coefficientsOfRats_values q.c.1 q.c.2).1,(coefficientsOfRats_values q.c.1 q.c.2).2]

/-- All six actual rational coordinate values satisfy the same reduced height bound. -/
def TriangleHeight (B : Nat) (q : Triangle Rat) : Prop :=
  ∀i : Fin 3, Height B (corner q i).1 ∧ Height B (corner q i).2

/-- Six coordinate denominator factors give an explicit exponent `6B` for the
stored common denominator and every integer coordinate numerator. -/
theorem encodeTriangle_bounded (q : Triangle Rat) (B : Nat) (h : TriangleHeight B q) :
    (encodeTriangle q).Bounded (2^(6*B)) := by
  have ha := coefficientsOfRats_binary_bound q.a.1 q.a.2 B
    (h 0).1.1 (h 0).1.2 (h 0).2.1 (h 0).2.2
  have hb := coefficientsOfRats_binary_bound q.b.1 q.b.2 B
    (h 1).1.1 (h 1).1.2 (h 1).2.1 (h 1).2.2
  have hc := coefficientsOfRats_binary_bound q.c.1 q.c.2 B
    (h 2).1.1 (h 2).1.2 (h 2).2.1 (h 2).2.2
  have hh := encodeThree_bounded ha hb hc
  have he : (B+B)+(B+B)+(B+B)=6*B := by omega
  simpa [encodeTriangle,←Nat.pow_add,he] using hh

/-- The two coefficients may have different reduced height bounds; the actual
common-denominator encoding adds their exponents. -/
theorem coefficientsOfRats_height {A B : Nat} {a b : Rat} (ha : Height A a) (hb : Height B b) :
    (coefficientsOfRats a b).Bounded (2^(A+B)) := by
  refine ⟨?_,?_,?_⟩
  · simpa [coefficientsOfRats,Nat.pow_add] using Nat.mul_le_mul ha.2 hb.2
  · simpa [coefficientsOfRats,Int.natAbs_mul,Int.natAbs_natCast,Nat.pow_add] using
      Nat.mul_le_mul ha.1 hb.2
  · simpa [coefficientsOfRats,Int.natAbs_mul,Int.natAbs_natCast,Nat.pow_add,Nat.mul_comm] using
      Nat.mul_le_mul hb.1 ha.2

end ConvexUnfolding.RootEncoding
