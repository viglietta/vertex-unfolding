module

public import ConvexUnfolding.Nets.Registered.Tools

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Counter loops: explicit size bound and quadratic accumulator growth

Module `ConvexUnfolding.Nets.Registered.Counter2`.

Proved:
* `iter_counter_size`: for a counter loop as in `iterateWord_polyTime_of_counter`
  (counter growth `≤ d`, accumulator growth `≤ c·|counter| + d`), every iterate satisfies
  `|iter f i a| ≤ (4+3d+c+cd)·(|a|+i+1)²` (an explicit all-input bound, used to bound the output
  of an inner loop inside an outer loop);
* `iterateWord_polyTime_of_counter2`: the same `PolyTime` conclusion when the accumulator grows by
  at most `c·(|counter|+1)²` per round (quadratic growth), on every input.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg3

open Complexity
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredIteration

theorem iter_counter_size (f : Word → Word) (c d : Nat)
    (hshape : ∀a, f a=pairWords (firstWord (f a)) (secondWord (f a)))
    (h1 : ∀a, (firstWord (f a)).length≤(firstWord a).length+d)
    (h2 : ∀a, (secondWord (f a)).length≤(secondWord a).length+c*(firstWord a).length+d) :
    ∀(i : Nat) (a : Word), (iter f i a).length≤(4+3*d+c+c*d)*((a.length+i+1)*(a.length+i+1)) := by
  intro i a
  have hX1 : 1≤a.length+i+1 := by omega
  have hXY : a.length+i+1≤(a.length+i+1)*(a.length+i+1) := Nat.le_mul_of_pos_right _ hX1
  cases i with
  | zero =>
    simp only [iter_zero]
    have : (a.length+0+1)*(a.length+0+1)≤(4+3*d+c+c*d)*((a.length+0+1)*(a.length+0+1)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  | succ j =>
    -- notation
    have hsa := pairShape' a
    generalize hX : a.length+(j+1)+1=X at hX1 hXY ⊢
    generalize hY : X*X=Y at hXY ⊢
    have hP : (firstWord a).length+d*(j+1)≤X+d*X := by
      have : d*(j+1)≤d*X := Nat.mul_le_mul_left d (by omega)
      omega
    have hF := iter_counter_first f d h1 (j+1) a
    have hG := iter_counter_second f c d (X+d*X) h1 h2 (j+1) a hP
    rw [iter_succ_outer] at hF hG
    rw [iter_succ_outer,hshape,pairWords_len]
    -- (j+1)*(c*(X+d*X)+d) ≤ c*Y + c*d*Y + d*Y
    have e1 : (j+1)*(c*(X+d*X)+d)≤X*(c*(X+d*X)+d) := Nat.mul_le_mul_right _ (by omega)
    have e2 : X*(c*(X+d*X)+d)=c*Y+c*d*Y+d*X := by
      rw [← hY]
      simp only [Nat.mul_add]
      rw [Nat.mul_comm X (c*X),Nat.mul_assoc c X X,Nat.mul_comm X (c*(d*X)),Nat.mul_comm X d,
        Nat.mul_assoc c (d*X) X,Nat.mul_assoc d X X,Nat.mul_assoc c d (X*X)]
    have e3 : d*X≤d*Y := Nat.mul_le_mul_left d hXY
    have e4 : (4+3*d+c+c*d)*Y=4*Y+3*(d*Y)+c*Y+c*d*Y := by
      simp only [Nat.add_mul,Nat.mul_assoc]
    rw [e4]
    omega

theorem iter_counter_second2 (f : Word → Word) (c d P : Nat)
    (h1 : ∀a, (firstWord (f a)).length≤(firstWord a).length+d)
    (h2 : ∀a, (secondWord (f a)).length≤(secondWord a).length+c*(((firstWord a).length+1)*((firstWord a).length+1))) :
    ∀(i : Nat) (a : Word), (firstWord a).length+d*i≤P →
      (secondWord (iter f i a)).length≤(secondWord a).length+i*(c*((P+1)*(P+1))) := by
  intro i
  induction i with
  | zero => intro a _; simp
  | succ i ih =>
    intro a ha
    rw [iter_succ]
    have e1 := h1 a
    have e2 := h2 a
    have hP : (firstWord (f a)).length+d*i≤P := by rw [Nat.mul_succ] at ha; omega
    have e3 := ih (f a) hP
    have hF : (firstWord a).length+1≤P+1 := by omega
    have e4 : c*(((firstWord a).length+1)*((firstWord a).length+1))≤c*((P+1)*(P+1)) :=
      Nat.mul_le_mul_left c (Nat.mul_le_mul hF hF)
    rw [Nat.succ_mul]
    omega

/-- A counter loop whose accumulator grows by at most `c·(|counter|+1)²` per round is registered
polynomial time on every input. -/
theorem iterateWord_polyTime_of_counter2 (f : Word → Word) (hf : PolyTime f) (c d : Nat)
    (hshape : ∀a, f a=pairWords (firstWord (f a)) (secondWord (f a)))
    (h1 : ∀a, (firstWord (f a)).length≤(firstWord a).length+d)
    (h2 : ∀a, (secondWord (f a)).length≤(secondWord a).length+c*(((firstWord a).length+1)*((firstWord a).length+1))) :
    PolyTime (iterateWord f) := by
  have hQ : PolynomialBound (fun L => (L+d*L+1)*(L+d*L+1)) :=
    ((PolynomialBound.identity.add ((PolynomialBound.constant d).mul PolynomialBound.identity)).add
      (PolynomialBound.constant 1)).mul
    ((PolynomialBound.identity.add ((PolynomialBound.constant d).mul PolynomialBound.identity)).add
      (PolynomialBound.constant 1))
  apply iterateWord_polyTime f hf (fun L => L+2*(L+d*L)+1+L+L*(c*((L+d*L+1)*(L+d*L+1))))
    (((((PolynomialBound.identity.add ((PolynomialBound.constant 2).mul
      (PolynomialBound.identity.add ((PolynomialBound.constant d).mul PolynomialBound.identity)))).add
        (PolynomialBound.constant 1)).add PolynomialBound.identity).add
      (PolynomialBound.identity.mul ((PolynomialBound.constant c).mul hQ))))
  intro L a b hlen i hi
  cases i with
  | zero => simp; omega
  | succ j =>
    have hsa := pairShape' a
    have hd1 : d*(j+1)≤d*L := Nat.mul_le_mul_left d (by omega)
    have hF := iter_counter_first f d h1 (j+1) a
    have hG := iter_counter_second2 f c d (L+d*L) h1 h2 (j+1) a (by omega)
    rw [iter_succ_outer] at hF hG
    rw [iter_succ_outer,hshape,pairWords_len]
    have hjL : (j+1)*(c*((L+d*L+1)*(L+d*L+1)))≤L*(c*((L+d*L+1)*(L+d*L+1))) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

end ConvexUnfolding.SectionI.Reg3
