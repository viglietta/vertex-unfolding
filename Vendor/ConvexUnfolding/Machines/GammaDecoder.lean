module

public import ConvexUnfolding.Machines.GammaNat
public import ConvexUnfolding.Input.BinaryTargetParser
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Bounded decoding of the literal Elias-gamma(n+1) syntax. The machine operates
only by Boolean stack instructions. A unary budget is spent whenever the
decoded natural number grows; an oversized malformed field is rejected before
its exponentially large unary representation can be constructed.
-/

@[expose] public section

namespace ConvexUnfolding.CNSVerifier

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (Registers set branch)
open ConvexUnfolding.BinaryTarget (bitValue readBits scanNat parseNat)
open ConvexUnfolding.MachineCounting.Serializer (Steps)

def readBounded (bound : Nat) : Nat → Nat → Word → Option (Nat × Word)
  | 0, n, bits => some (n,bits)
  | _+1, _, [] => none
  | k+1, n, b::bits =>
    let next := 2*n+1+bitValue b
    if next≤bound then readBounded bound k next bits else none

def scanBounded (bound : Nat) (zeros : Nat) : Word → Option (Nat × Word)
  | [] => none
  | false::bits => scanBounded bound (zeros+1) bits
  | true::bits => readBounded bound zeros 0 bits

def decodeBounded (bound : Nat) : Word → Option (Nat × Word) := scanBounded bound 0

theorem readBits_lower (k a : Nat) (bits : Word) (m : Nat) (tail : Word)
    (h : readBits k a bits=some (m,tail)) : a≤m := by
  induction k generalizing a bits with
  | zero =>
    have he : a=m := by simpa [readBits] using congrArg (fun x => x.map Prod.fst) h
    omega
  | succ k ih =>
    cases bits with
    | nil => simp [readBits] at h
    | cons b bits =>
      have hh := ih (2*a+bitValue b) bits h
      omega

theorem readBounded_correct (bound k n : Nat) (bits : Word)
    (hn : n≤bound) (m : Nat) (tail : Word) :
    readBounded bound k n bits=some (m,tail) ↔
      readBits k (n+1) bits=some (m+1,tail) ∧ m≤bound := by
  induction k generalizing n bits with
  | zero => simp [readBounded,readBits]; omega
  | succ k ih =>
    cases bits with
    | nil => simp [readBounded,readBits]
    | cons b bits =>
      have he : 2*(n+1)+bitValue b=(2*n+1+bitValue b)+1 := by omega
      simp only [readBounded,readBits,he]
      by_cases hb : 2*n+1+bitValue b≤bound
      · simp only [hb,↓reduceIte]
        exact ih _ bits hb
      · simp only [hb,↓reduceIte]
        constructor
        · intro hh; cases hh
        · rintro ⟨hr,hm⟩
          have hl := readBits_lower k ((2*n+1+bitValue b)+1) bits (m+1) tail hr
          omega

theorem scanBounded_correct (bound zeros : Nat) (bits : Word) (n : Nat) (tail : Word) :
    scanBounded bound zeros bits=some (n,tail) ↔
      scanNat zeros bits=some (n,tail) ∧ n≤bound := by
  induction bits generalizing zeros with
  | nil => simp [scanBounded,scanNat]
  | cons b bits ih =>
    cases b with
    | false => exact ih (zeros+1)
    | true =>
      rw [scanBounded,readBounded_correct bound zeros 0 bits (by omega)]
      simp only [Nat.zero_add]
      unfold scanNat
      cases hr : readBits zeros 1 bits with
      | none => simp
      | some pair =>
        rcases pair with ⟨v,t⟩
        have hl := readBits_lower zeros 1 bits v t hr
        simp only [Option.some.injEq,Prod.mk.injEq,Option.map_some]
        have he : v=n+1 ↔ v-1=n := by omega
        rw [he]

theorem decodeBounded_correct (bound : Nat) (bits : Word) (n : Nat) (tail : Word) :
    decodeBounded bound bits=some (n,tail) ↔
      parseNat bits=some (n,tail) ∧ n≤bound := scanBounded_correct bound 0 bits n tail

abbrev Reg := Fin 6
abbrev Store := Registers 5

def regs (input counter value budget temporary carry : Word) : Store :=
  fun i => if i=0 then input else if i=1 then counter else if i=2 then value
    else if i=3 then budget else if i=4 then temporary else carry

@[simp] theorem regs_get0 (w c v b t f : Word) : regs w c v b t f 0=w := rfl
@[simp] theorem regs_get1 (w c v b t f : Word) : regs w c v b t f 1=c := rfl
@[simp] theorem regs_get2 (w c v b t f : Word) : regs w c v b t f 2=v := rfl
@[simp] theorem regs_get3 (w c v b t f : Word) : regs w c v b t f 3=b := rfl
@[simp] theorem regs_get4 (w c v b t f : Word) : regs w c v b t f 4=t := rfl
@[simp] theorem regs_get5 (w c v b t f : Word) : regs w c v b t f 5=f := rfl

@[simp] theorem set_regs0 (w c v b t f x : Word) :
    set (regs w c v b t f) 0 x=regs x c v b t f := by
  simp [funext_iff,Fin.forall_fin_succ,regs,StackMachine.set]
@[simp] theorem set_regs1 (w c v b t f x : Word) :
    set (regs w c v b t f) 1 x=regs w x v b t f := by
  simp [funext_iff,Fin.forall_fin_succ,regs,StackMachine.set]
@[simp] theorem set_regs2 (w c v b t f x : Word) :
    set (regs w c v b t f) 2 x=regs w c x b t f := by
  simp [funext_iff,Fin.forall_fin_succ,regs,StackMachine.set]
@[simp] theorem set_regs3 (w c v b t f x : Word) :
    set (regs w c v b t f) 3 x=regs w c v x t f := by
  simp [funext_iff,Fin.forall_fin_succ,regs,StackMachine.set]
@[simp] theorem set_regs4 (w c v b t f x : Word) :
    set (regs w c v b t f) 4 x=regs w c v b x f := by
  simp [funext_iff,Fin.forall_fin_succ,regs,StackMachine.set]
@[simp] theorem set_regs5 (w c v b t f x : Word) :
    set (regs w c v b t f) 5 x=regs w c v b t x := by
  simp [funext_iff,Fin.forall_fin_succ,regs,StackMachine.set]

abbrev unary (n : Nat) : Word := List.replicate n true

/-- Six registers, eighteen finite control states, no arithmetic instruction. -/
def decoder : Program 5 (Fin 18) where
  start := 0
  code q := if q=0 then .pop 0 17 1 2
    else if q=1 then .push 1 true 0
    else if q=2 then .pop 1 16 3 3
    else if q=3 then .pop 0 17 5 4
    else if q=4 then .push 5 true 5
    else if q=5 then .pop 2 9 6 6
    else if q=6 then .pop 3 17 7 7
    else if q=7 then .push 4 true 8
    else if q=8 then .push 4 true 5
    else if q=9 then .pop 3 17 10 10
    else if q=10 then .push 4 true 11
    else if q=11 then .pop 5 14 12 12
    else if q=12 then .pop 3 17 13 13
    else if q=13 then .push 4 true 14
    else if q=14 then .pop 4 2 15 15
    else if q=15 then .push 2 true 14
    else if q=16 then .halt true
    else .halt false

end ConvexUnfolding.CNSVerifier
