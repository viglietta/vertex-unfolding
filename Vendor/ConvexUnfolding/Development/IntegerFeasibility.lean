module

public import ConvexUnfolding.Development.RationalTriangleTransfer

/-!
# Integer execution and binary-height bounds for exact affine feasibility

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The same executable elimination functions run on Int. Their result is proved
equal to the rational-field result. Coefficient bounds describe the actual
integer expressions evaluated by the checker; they do not assert a Turing
machine time bound or complexity-class membership.
-/

@[expose] public section

namespace ConvexUnfolding.IntegerFeasibility

open Lean.Grind LinearFeasibility

/-- Interpret one-variable integer coefficients as actual rational numbers. -/
def rationalOne (q : LinearFeasibility.One Int) : LinearFeasibility.One Rat :=
  ⟨(q.a : Rat), (q.c : Rat)⟩

/-- Interpret two-variable integer coefficients as actual rational numbers. -/
def rationalTwo (q : Two Int) : Two Rat := ⟨(q.a : Rat), (q.b : Rat), (q.c : Rat)⟩

/-- Integer negativity is preserved and reflected by rational interpretation. -/
theorem intCast_negative (z : Int) : (z : Rat)<0 ↔ z<0 := Rat.intCast_lt_intCast

/-- Integer and rational executions of the one-variable checker agree exactly. -/
theorem check1_integer (qs : List (LinearFeasibility.One Int)) :
    check1 (qs.map rationalOne) = check1 qs := by
  simp only [check1, List.all_map, Function.comp_def, rationalOne,
    ← Rat.intCast_mul, ← Rat.intCast_sub, Rat.intCast_pos, intCast_negative,
    Rat.intCast_eq_zero_iff]

/-- Pair elimination commutes with integer-to-rational interpretation. -/
theorem combine_integer (p n : Two Int) :
    combine (rationalTwo p) (rationalTwo n) = rationalOne (combine p n) := by
  simp [combine, rationalTwo, rationalOne]

/-- The elimination list has identical interpreted coefficients. -/
theorem eliminate_integer (qs : List (Two Int)) :
    eliminate (qs.map rationalTwo) = (eliminate qs).map rationalOne := by
  simp only [eliminate, List.filter_map, Function.comp_def, rationalTwo,
    Rat.intCast_eq_zero_iff, Rat.intCast_pos, intCast_negative,
    List.map_map, List.map_append, List.map_flatMap, List.flatMap_map]
  congr 1
  apply congrArg (fun f : Two Int → List (LinearFeasibility.One Rat) =>
    (qs.filter fun p => decide (0<p.a)).flatMap f)
  funext p
  apply List.map_congr_left
  intro n hn
  exact combine_integer p n

/-- The complete executable checker has exactly the same answer on Int and Rat. -/
theorem check2_integer (qs : List (Two Int)) :
    check2 (qs.map rationalTwo) = check2 qs := by
  unfold check2
  rw [eliminate_integer, check1_integer]

/-- Integer computation decides feasibility over the actual rational field. -/
theorem integer_check_correct (qs : List (Two Int)) :
    check2 qs = true ↔ Feasible2 (qs.map rationalTwo) := by
  rw [← check2_integer, check2_correct]

/-- Integer computation decides feasibility of the same coefficients in any ordered field. -/
theorem integer_check_over_ordered_field
    {K : Type u} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
    [Std.IsLinearOrder K] [OrderedRing K] (qs : List (Two Int)) :
    check2 qs = true ↔ Feasible2
      ((qs.map rationalTwo).map (RationalTriangleTransfer.liftTwo (K:=K))) := by
  classical
  exact (integer_check_correct qs).trans (RationalTriangleTransfer.feasible2_lift _).symm

/-- All coefficients of a one-variable integer expression have the stated magnitude bound. -/
def OneBound (H : Nat) (q : LinearFeasibility.One Int) : Prop :=
  q.a.natAbs ≤ H ∧ q.c.natAbs ≤ H

/-- All coefficients of a two-variable integer expression have the stated magnitude bound. -/
def TwoBound (H : Nat) (q : Two Int) : Prop :=
  q.a.natAbs ≤ H ∧ q.b.natAbs ≤ H ∧ q.c.natAbs ≤ H

/-- One cancellation of two bounded products grows the bound to `2H²`. -/
def grow (H : Nat) : Nat := 2*(H*H)

/-- A cross difference of bounded integer products has bounded magnitude. -/
theorem cross_bound (a b c d : Int) (H : Nat)
    (ha : a.natAbs≤H) (hb : b.natAbs≤H) (hc : c.natAbs≤H) (hd : d.natAbs≤H) :
    (a*b-c*d).natAbs ≤ grow H := by
  calc
    (a*b-c*d).natAbs ≤ (a*b).natAbs+(c*d).natAbs := Int.natAbs_sub_le _ _
    _ = a.natAbs*b.natAbs+c.natAbs*d.natAbs := by rw [Int.natAbs_mul, Int.natAbs_mul]
    _ ≤ H*H+H*H := Nat.add_le_add (Nat.mul_le_mul ha hb) (Nat.mul_le_mul hc hd)
    _ = grow H := by simp [grow, Nat.two_mul]

/-- The coefficient growth bound also dominates each original magnitude. -/
theorem self_le_grow (H : Nat) : H ≤ grow H := by
  have h := Nat.le_mul_self H
  unfold grow
  omega

/-- Projection of a bounded constraint remains within the elimination bound. -/
theorem project_bound (q : Two Int) (H : Nat) (h : TwoBound H q) :
    OneBound (grow H) (project q) := by
  obtain ⟨_, hb, hc⟩ := h
  exact ⟨Nat.le_trans hb (self_le_grow H), Nat.le_trans hc (self_le_grow H)⟩

/-- Every combined constraint has coefficient magnitudes at most `2H²`. -/
theorem combine_bound (p n : Two Int) (H : Nat)
    (hp : TwoBound H p) (hn : TwoBound H n) : OneBound (grow H) (combine p n) := by
  obtain ⟨hpa, hpb, hpc⟩ := hp
  obtain ⟨hna, hnb, hnc⟩ := hn
  exact ⟨cross_bound _ _ _ _ H hpa hnb hna hpb,
    cross_bound _ _ _ _ H hpa hnc hna hpc⟩

/-- Every actual output of the elimination routine satisfies the coefficient bound. -/
theorem eliminate_bound (qs : List (Two Int)) (H : Nat)
    (h : ∀ q ∈ qs, TwoBound H q) : ∀ q ∈ eliminate qs, OneBound (grow H) q := by
  intro q hq
  simp only [eliminate, List.mem_append] at hq
  rcases hq with hz | hp
  · obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp hz
    have hm := (List.mem_filter.mp hpm).1
    exact project_bound p H (h p hm)
  · obtain ⟨p, hpm, hq⟩ := List.mem_flatMap.mp hp
    obtain ⟨n, hnm, rfl⟩ := List.mem_map.mp hq
    exact combine_bound p n H (h p (List.mem_filter.mp hpm).1)
      (h n (List.mem_filter.mp hnm).1)

/-- The final cross-product comparisons use integers of magnitude at most `8H⁴`. -/
theorem final_comparison_bound (qs : List (Two Int)) (H : Nat)
    (h : ∀ q ∈ qs, TwoBound H q) (p n : LinearFeasibility.One Int)
    (hp : p ∈ eliminate qs) (hn : n ∈ eliminate qs) :
    (p.a*n.c-n.a*p.c).natAbs ≤ grow (grow H) := by
  obtain ⟨hpa, hpc⟩ := eliminate_bound qs H h p hp
  obtain ⟨hna, hnc⟩ := eliminate_bound qs H h n hn
  exact cross_bound _ _ _ _ (grow H) hpa hnc hna hpc

/-- The iterated growth expression is exactly `8H⁴`. -/
theorem twice_grow (H : Nat) : grow (grow H) = 8*H^4 := by
  unfold grow
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  grind

/-- A `B`-bit coefficient bound becomes a `2B+1` power-of-two bound after elimination. -/
theorem grow_binary_bound (H B : Nat) (h : H≤2^B) : grow H ≤ 2^(2*B+1) := by
  calc
    grow H ≤ 2*((2^B)*(2^B)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul h h)
    _ = 2^(2*B+1) := by
      rw [show 2*B+1=B+B+1 by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      exact Nat.mul_comm _ _

/-- The final comparison magnitude has a power-of-two bound linear in input bit size. -/
theorem twice_grow_binary_bound (H B : Nat) (h : H≤2^B) :
    grow (grow H) ≤ 2^(4*B+3) := by
  have h1 := grow_binary_bound H B h
  have h2 := grow_binary_bound (grow H) (2*B+1) h1
  have he : 2*(2*B+1)+1=4*B+3 := by omega
  simpa only [he] using h2

/-- The ordinary binary length of the magnitude; the sign needs at most one additional bit. -/
def magnitudeBits (z : Int) : Nat := if z.natAbs=0 then 0 else z.natAbs.log2+1

/-- An integer bounded by `2^B` has at most `B+1` binary magnitude bits. -/
theorem magnitudeBits_of_bound (z : Int) (B : Nat) (h : z.natAbs≤2^B) :
    magnitudeBits z ≤ B+1 := by
  by_cases hz : z.natAbs=0
  · simp [magnitudeBits, hz]
  · have hp : 0 < 2^B := Nat.pow_pos (by decide)
    have hlt : z.natAbs < 2^(B+1) := by rw [Nat.pow_succ]; omega
    have hlog := (Nat.log2_lt hz).mpr hlt
    simp only [magnitudeBits, hz, ↓reduceIte]
    omega

/-- Every final comparison uses at most `4B+4` binary magnitude bits. -/
theorem final_comparison_bits (qs : List (Two Int)) (H B : Nat)
    (h : ∀ q ∈ qs, TwoBound H q) (hH : H≤2^B)
    (p n : LinearFeasibility.One Int) (hp : p ∈ eliminate qs) (hn : n ∈ eliminate qs) :
    magnitudeBits (p.a*n.c-n.a*p.c) ≤ 4*B+4 := by
  have h1 := final_comparison_bound qs H h p n hp hn
  have h2 := twice_grow_binary_bound H B hH
  have h3 := magnitudeBits_of_bound (p.a*n.c-n.a*p.c) (4*B+3) (Nat.le_trans h1 h2)
  omega

/-- The length of a mapped Cartesian product is the product of the lengths. -/
theorem flatMap_map_length {A B C : Type} (as : List A) (bs : List B) (f : A → B → C) :
    (as.flatMap fun a => bs.map (f a)).length = as.length*bs.length := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-- Elimination emits at most `n+n²` inequalities from `n` input inequalities. -/
theorem eliminate_length (qs : List (Two Int)) :
    (eliminate qs).length ≤ qs.length+qs.length*qs.length := by
  unfold eliminate
  rw [List.length_append, List.length_map, flatMap_map_length]
  exact Nat.add_le_add (List.length_filter_le _ qs)
    (Nat.mul_le_mul (List.length_filter_le _ qs) (List.length_filter_le _ qs))

end ConvexUnfolding.IntegerFeasibility
