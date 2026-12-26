module

public import ConvexUnfolding.Machines.Arithmetic.BinaryDivideWords

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Canonical unsigned binary words obtained by removing only high zero bits.
The numerical lower bound for a nonempty canonical word prevents repeated
Euclidean remainder computations from growing their representation size.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity

def stripZeros : Word → Word
  | false::bs => stripZeros bs
  | bs => bs

def trim (w : Word) : Word := (stripZeros w.reverse).reverse

def Canonical (w : Word) : Prop := w=[] ∨ ∃bs, w=bs++[true]

theorem stripZeros_length (w : Word) : (stripZeros w).length≤w.length := by
  induction w with
  | nil => simp [stripZeros]
  | cons b bs ih => cases b <;> simp [stripZeros] <;> omega

theorem stripZeros_shape (w : Word) : stripZeros w=[] ∨ ∃bs,stripZeros w=true::bs := by
  induction w with
  | nil => exact Or.inl rfl
  | cons b bs ih =>
    cases b
    · exact ih
    · exact Or.inr ⟨bs,rfl⟩

theorem stripZeros_value_reverse (w : Word) : value (stripZeros w).reverse=value w.reverse := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simpa [stripZeros,List.reverse_cons,value_append,value,bit] using ih
    · rfl

theorem trim_value (w : Word) : value (trim w)=value w := by
  simpa [trim] using stripZeros_value_reverse w.reverse

theorem trim_length (w : Word) : (trim w).length≤w.length := by
  simpa [trim] using stripZeros_length w.reverse

theorem trim_canonical (w : Word) : Canonical (trim w) := by
  rcases stripZeros_shape w.reverse with hz | ⟨bs,hb⟩
  · exact Or.inl (by simp [trim,hz])
  · exact Or.inr ⟨bs.reverse,by simp [trim,hb]⟩

/-- A canonical positive word of width `k+1` has its highest bit set and
therefore represents a number at least `2^k`. -/
theorem canonical_lower (w : Word) (hc : Canonical w) (hne : w≠[]) :
    2^(w.length-1)≤value w := by
  rcases hc with hz | ⟨bs,hb⟩
  · exact False.elim (hne hz)
  · subst w
    simp [List.length_append,value_append,value,bit]

theorem canonical_length_of_value_lt (w : Word) (B : Nat) (hc : Canonical w)
    (hv : value w<2^B) : w.length≤B := by
  by_cases hz : w=[]
  · simp [hz]
  · have hl := canonical_lower w hc hz
    by_cases hb : w.length≤B
    · exact hb
    · have hm : B≤w.length-1 := by omega
      have hp := Nat.pow_le_pow_right (by decide : 0<2) hm
      omega

theorem trim_length_of_value_lt (w : Word) (B : Nat) (hv : value w<2^B) :
    (trim w).length≤B := by
  apply canonical_length_of_value_lt (trim w) B (trim_canonical w)
  simpa only [trim_value] using hv

theorem trim_eq_nil_iff (w : Word) : trim w=[] ↔ value w=0 := by
  constructor
  · intro h
    rw [←trim_value w,h]
    rfl
  · intro h
    have hl := trim_length_of_value_lt w 0 (by simp [h])
    cases hx : trim w with
    | nil => rfl
    | cons b bs => simp [hx] at hl

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
