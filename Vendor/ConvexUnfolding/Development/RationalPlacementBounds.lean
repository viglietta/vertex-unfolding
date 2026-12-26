module

public import Init

/-!
# Integer bounds for rational triangle attachment

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

This module proves the arithmetic size bound for a concrete common-denominator
triangle attachment and its iteration. It uses no real-number surrogate and
does not assert a geometric equivalence or machine-based NP membership.
-/

@[expose] public section

namespace ConvexUnfolding.RationalArea

/-- The integer numerator of one coordinate in a rational affine attachment. -/
def affineScalar (q a b x₀ x₁ y₀ y₁ : Int) : Int :=
  q * x₀ + a * (x₁ - x₀) + b * (y₁ - y₀)

/-- Three coefficients of absolute size at most `H` amplify four input
numerators of absolute size at most `M` by at most `5H`. -/
theorem affineScalar_bound {q a b x₀ x₁ y₀ y₁ : Int} {H M : Nat}
    (hq : q.natAbs ≤ H) (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H)
    (hx₀ : x₀.natAbs ≤ M) (hx₁ : x₁.natAbs ≤ M)
    (hy₀ : y₀.natAbs ≤ M) (hy₁ : y₁.natAbs ≤ M) :
    (affineScalar q a b x₀ x₁ y₀ y₁).natAbs ≤ 5 * H * M := by
  have hdx : (x₁ - x₀).natAbs ≤ 2 * M := by
    have h := Int.natAbs_sub_le x₁ x₀
    omega
  have hdy : (y₁ - y₀).natAbs ≤ 2 * M := by
    have h := Int.natAbs_sub_le y₁ y₀
    omega
  have h0 : (q * x₀).natAbs ≤ H * M := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hq hx₀
  have h1 : (a * (x₁ - x₀)).natAbs ≤ H * (2 * M) := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul ha hdx
  have h2 : (b * (y₁ - y₀)).natAbs ≤ H * (2 * M) := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hb hdy
  have h3 := Int.natAbs_add_le (q * x₀) (a * (x₁ - x₀))
  have h4 := Int.natAbs_add_le
    (q * x₀ + a * (x₁ - x₀)) (b * (y₁ - y₀))
  have htwice : H * (2 * M) = 2 * (H * M) := by
    exact Nat.mul_left_comm H 2 M
  have hfive : 5 * H * M = 5 * (H * M) := Nat.mul_assoc ..
  unfold affineScalar
  omega

/-- Parallel and signed perpendicular attachment coefficients `a/q,b/q`. -/
structure Coefficients where
  denominator : Nat
  denominator_positive : 0 < denominator
  parallel : Int
  perpendicular : Int

/-- A common height bound on the denominator and signed coefficient numerators. -/
def Coefficients.Bounded (H : Nat) (c : Coefficients) : Prop :=
  c.denominator ≤ H ∧ c.parallel.natAbs ≤ H ∧ c.perpendicular.natAbs ≤ H

/-- Three planar points represented with one positive common denominator. -/
structure RationalTriangle where
  denominator : Nat
  denominator_positive : 0 < denominator
  numerator : Fin 3 → Int × Int

/-- All six signed numerators and the common denominator are bounded by `M`. -/
def RationalTriangle.Bounded (M : Nat) (t : RationalTriangle) : Prop :=
  t.denominator ≤ M ∧ ∀ i,
    (t.numerator i).1.natAbs ≤ M ∧ (t.numerator i).2.natAbs ≤ M

/-- Attach a new triangle on ordered corners `i,j` of its parent. The first two
corners are carried over exactly; the third has coordinates
`A + (a/q)(B-A) + (b/q)J(B-A)`. -/
def attach (c : Coefficients) (t : RationalTriangle) (i j : Fin 3) : RationalTriangle where
  denominator := t.denominator * c.denominator
  denominator_positive := Nat.mul_pos t.denominator_positive c.denominator_positive
  numerator k :=
    if k.val = 0 then
      ((c.denominator : Int) * (t.numerator i).1,
       (c.denominator : Int) * (t.numerator i).2)
    else if k.val = 1 then
      ((c.denominator : Int) * (t.numerator j).1,
       (c.denominator : Int) * (t.numerator j).2)
    else
      (affineScalar c.denominator c.parallel (-c.perpendicular)
        (t.numerator i).1 (t.numerator j).1 (t.numerator i).2 (t.numerator j).2,
       affineScalar c.denominator c.parallel c.perpendicular
        (t.numerator i).2 (t.numerator j).2 (t.numerator i).1 (t.numerator j).1)

/-- One actual attachment multiplies the common numerator/denominator bound
by at most `5H`; reducing fractions is unnecessary. -/
theorem attach_bounded {H M : Nat} {c : Coefficients} {t : RationalTriangle}
    (hc : c.Bounded H) (ht : t.Bounded M) (i j : Fin 3) :
    (attach c t i j).Bounded (5 * H * M) := by
  obtain ⟨hq, ha, hb⟩ := hc
  obtain ⟨hd, hp⟩ := ht
  have hq' : (c.denominator : Int).natAbs ≤ H := by simpa using hq
  have hsmall : H * M ≤ 5 * H * M := by
    calc
      H * M = 1 * (H * M) := by rw [Nat.one_mul]
      _ ≤ 5 * (H * M) := Nat.mul_le_mul_right _ (by decide)
      _ = 5 * H * M := (Nat.mul_assoc ..).symm
  constructor
  · change t.denominator * c.denominator ≤ _
    exact Nat.le_trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul hd hq) hsmall
  · intro k
    simp only [attach]
    split
    · constructor <;> rw [Int.natAbs_mul]
      · exact Nat.le_trans (Nat.mul_le_mul hq' (hp i).1) hsmall
      · exact Nat.le_trans (Nat.mul_le_mul hq' (hp i).2) hsmall
    · split
      · constructor <;> rw [Int.natAbs_mul]
        · exact Nat.le_trans (Nat.mul_le_mul hq' (hp j).1) hsmall
        · exact Nat.le_trans (Nat.mul_le_mul hq' (hp j).2) hsmall
      · exact ⟨affineScalar_bound hq' ha (by simpa using hb)
          (hp i).1 (hp j).1 (hp i).2 (hp j).2,
          affineScalar_bound hq' ha hb (hp i).2 (hp j).2 (hp i).1 (hp j).1⟩

/-- One step along a rooted face-tree path, including its selected parent edge. -/
structure Attachment where
  coefficients : Coefficients
  first : Fin 3
  second : Fin 3

/-- Develop a path by the concrete common-denominator attachment algorithm. -/
def developAlong (t : RationalTriangle) : List Attachment → RationalTriangle
  | [] => t
  | step :: rest => developAlong
      (attach step.coefficients t step.first step.second) rest

/-- The final denominator is exactly the root denominator times one coefficient
denominator for every face attachment; it is not repeatedly squared by sums. -/
theorem developAlong_denominator (t : RationalTriangle) (steps : List Attachment) :
    (developAlong t steps).denominator =
      t.denominator * (steps.map (fun step => step.coefficients.denominator)).prod := by
  induction steps generalizing t with
  | nil => simp [developAlong]
  | cons step steps ih =>
    simp only [developAlong, ih, attach, List.map_cons, List.prod_cons]
    exact Nat.mul_assoc ..

/-- Shared denominators prevent repeated rational additions from causing
exponential growth in bit length: a path of length `n` has magnitude bound
`M*(5H)^n`. -/
theorem developAlong_bounded {H M : Nat} {t : RationalTriangle} {steps : List Attachment}
    (ht : t.Bounded M)
    (hs : ∀ step ∈ steps, step.coefficients.Bounded H) :
    (developAlong t steps).Bounded (M * (5 * H) ^ steps.length) := by
  induction steps generalizing t M with
  | nil => simpa [developAlong] using ht
  | cons step steps ih =>
    have hc := hs step (by simp)
    have htail : ∀ entry ∈ steps, entry.coefficients.Bounded H := by
      intro entry he
      exact hs entry (by simp [he])
    have h := ih (attach_bounded hc ht step.first step.second) htail
    simpa [developAlong, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- Convert the magnitude bound into an explicit linear bound on the exponent
of two, hence on binary numerator and denominator length. -/
theorem height_bound_le_pow {H M K R n : Nat}
    (hH : H ≤ 2 ^ K) (hM : M ≤ 2 ^ R) :
    M * (5 * H) ^ n ≤ 2 ^ (R + (K + 3) * n) := by
  have hf : 5 * H ≤ 2 ^ (K + 3) := by
    calc
      5 * H ≤ 8 * 2 ^ K := Nat.mul_le_mul (by decide) hH
      _ = 2 ^ (K + 3) := by rw [Nat.pow_add]; simp [Nat.mul_comm]
  calc
    M * (5 * H) ^ n ≤ 2 ^ R * (2 ^ (K + 3)) ^ n :=
      Nat.mul_le_mul hM (Nat.pow_le_pow_left hf n)
    _ = 2 ^ R * 2 ^ ((K + 3) * n) := by rw [Nat.pow_mul]
    _ = 2 ^ (R + (K + 3) * n) := (Nat.pow_add ..).symm

/-- Monotonicity of the common numerator/denominator size predicate. -/
theorem RationalTriangle.Bounded.mono {M N : Nat} {t : RationalTriangle}
    (h : t.Bounded M) (hMN : M ≤ N) : t.Bounded N := by
  exact ⟨Nat.le_trans h.1 hMN, fun i =>
    ⟨Nat.le_trans (h.2 i).1 hMN, Nat.le_trans (h.2 i).2 hMN⟩⟩

/-- Final binary-exponent bound for every rational triangle produced on a path. -/
theorem developAlong_binary_bound {H M K R : Nat} {t : RationalTriangle}
    {steps : List Attachment} (ht : t.Bounded M)
    (hs : ∀ step ∈ steps, step.coefficients.Bounded H)
    (hH : H ≤ 2 ^ K) (hM : M ≤ 2 ^ R) :
    (developAlong t steps).Bounded (2 ^ (R + (K + 3) * steps.length)) :=
  (developAlong_bounded ht hs).mono (height_bound_le_pow hH hM)

end ConvexUnfolding.RationalArea
