module

public import ConvexUnfolding.Machines.GammaDecoder
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Counted primitive execution of the bounded gamma decoder, including all
overflow and truncated-input rejection paths.
-/

@[expose] public section

namespace ConvexUnfolding.CNSVerifier

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (Registers set branch)
open ConvexUnfolding.BinaryTarget (bitValue)
open ConvexUnfolding.MachineCounting.Serializer (Steps replicate_append_bit)

theorem double_success (n a : Nat) (w c t f : Word) :
    Steps decoder 5 (regs w c (unary n) (unary (n+a)) t f) (4*n+1) 9
      (regs w c [] (unary a) (unary (2*n)++t) f) := by
  induction n generalizing t with
  | zero =>
    apply Steps.next (q' := 9) (r' := regs w c [] (unary a) t f)
    · simp [StackProgram.step,decoder,unary,branch]
    · exact Steps.refl
  | succ n ih =>
    have h1 : StackProgram.step decoder 5
        (regs w c (unary (n+1)) (unary (n+1+a)) t f) =
        .inr (6,regs w c (unary n) (unary (n+1+a)) t f) := by
      simp [StackProgram.step,decoder,unary,List.replicate_succ,branch]
    have h2 : StackProgram.step decoder 6
        (regs w c (unary n) (unary (n+1+a)) t f) =
        .inr (7,regs w c (unary n) (unary (n+a)) t f) := by
      have he : n+1+a=(n+a)+1 := by omega
      simp [StackProgram.step,decoder,unary,he,List.replicate_succ,branch]
    have h3 : StackProgram.step decoder 7
        (regs w c (unary n) (unary (n+a)) t f) =
        .inr (8,regs w c (unary n) (unary (n+a)) (true::t) f) := by
      simp [StackProgram.step,decoder]
    have h4 : StackProgram.step decoder 8
        (regs w c (unary n) (unary (n+a)) (true::t) f) =
        .inr (5,regs w c (unary n) (unary (n+a)) (true::true::t) f) := by
      simp [StackProgram.step,decoder]
    have hh := Steps.next h1 (Steps.next h2 (Steps.next h3 (Steps.next h4 (ih (true::true::t)))))
    have he : unary (2*n)++true::true::t=unary (2*(n+1))++t := by
      rw [replicate_append_bit,replicate_append_bit]
      congr 2
    simpa [Nat.mul_add,Nat.add_assoc,he] using hh

theorem double_failure (budget extra : Nat) (w c t f : Word) :
    ∃ out, Exec decoder 5 (regs w c (unary (budget+extra+1)) (unary budget) t f)
      (4*budget+3) (false,out) := by
  induction budget generalizing t with
  | zero =>
    refine ⟨regs w c (unary extra) [] t f, ?_⟩
    apply Exec.next (q' := 6) (r' := regs w c (unary extra) [] t f)
    · simp [StackProgram.step,decoder,unary,List.replicate_succ,branch]
    · apply Exec.next (q' := 17) (r' := regs w c (unary extra) [] t f)
      · simp [StackProgram.step,decoder,branch]
      · exact .halt (by simp [StackProgram.step,decoder])
  | succ budget ih =>
    obtain ⟨out,hh⟩ := ih (true::true::t)
    have he : budget+1+extra+1=(budget+extra+1)+1 := by omega
    have h1 : StackProgram.step decoder 5
        (regs w c (unary (budget+1+extra+1)) (unary (budget+1)) t f) =
        .inr (6,regs w c (unary (budget+extra+1)) (unary (budget+1)) t f) := by
      simp [StackProgram.step,decoder,unary,he,List.replicate_succ,branch]
    have h2 : StackProgram.step decoder 6
        (regs w c (unary (budget+extra+1)) (unary (budget+1)) t f) =
        .inr (7,regs w c (unary (budget+extra+1)) (unary budget) t f) := by
      simp [StackProgram.step,decoder,unary,List.replicate_succ,branch]
    have h3 : StackProgram.step decoder 7
        (regs w c (unary (budget+extra+1)) (unary budget) t f) =
        .inr (8,regs w c (unary (budget+extra+1)) (unary budget) (true::t) f) := by
      simp [StackProgram.step,decoder]
    have h4 : StackProgram.step decoder 8
        (regs w c (unary (budget+extra+1)) (unary budget) (true::t) f) =
        .inr (5,regs w c (unary (budget+extra+1)) (unary budget) (true::true::t) f) := by
      simp [StackProgram.step,decoder]
    refine ⟨out,?_⟩
    simpa [Nat.mul_add,Nat.add_assoc] using Exec.next h1 (Exec.next h2 (Exec.next h3 (Exec.next h4 hh)))

theorem restore_value (n : Nat) (w c v budget : Word) :
    Steps decoder 14 (regs w c v budget (unary n) []) (2*n+1) 2
      (regs w c (unary n++v) budget [] []) := by
  induction n generalizing v with
  | zero =>
    apply Steps.next (q' := 2) (r' := regs w c v budget [] [])
    · simp [StackProgram.step,decoder,unary,branch]
    · exact Steps.refl
  | succ n ih =>
    have h1 : StackProgram.step decoder 14 (regs w c v budget (unary (n+1)) []) =
        .inr (15,regs w c v budget (unary n) []) := by
      simp [StackProgram.step,decoder,unary,List.replicate_succ,branch]
    have h2 : StackProgram.step decoder 15 (regs w c v budget (unary n) []) =
        .inr (14,regs w c (true::v) budget (unary n) []) := by
      simp [StackProgram.step,decoder]
    have hh := Steps.next h1 (Steps.next h2 (ih (true::v)))
    have he : unary n++true::v=unary (n+1)++v := replicate_append_bit n true v
    simpa [Nat.mul_add,Nat.add_assoc,he] using hh

def flag (b : Bool) : Word := if b then [true] else []

theorem advance_success (n a : Nat) (b : Bool) (w c : Word) :
    Steps decoder 5
      (regs w c (unary n) (unary (n+1+bitValue b+a)) [] (flag b))
      (8*n+7+4*bitValue b) 2
      (regs w c (unary (2*n+1+bitValue b)) (unary a) [] []) := by
  cases b with
  | false =>
    have hd := double_success n (a+1) w c [] []
    simp only [List.append_nil] at hd
    have h1 : StackProgram.step decoder 9 (regs w c [] (unary (a+1)) (unary (2*n)) []) =
        .inr (10,regs w c [] (unary a) (unary (2*n)) []) := by
      simp [StackProgram.step,decoder,unary,List.replicate_succ,branch]
    have h2 : StackProgram.step decoder 10 (regs w c [] (unary a) (unary (2*n)) []) =
        .inr (11,regs w c [] (unary a) (unary (2*n+1)) []) := by
      simp [StackProgram.step,decoder,unary,List.replicate_succ]
    have h3 : StackProgram.step decoder 11 (regs w c [] (unary a) (unary (2*n+1)) []) =
        .inr (14,regs w c [] (unary a) (unary (2*n+1)) []) := by
      simp [StackProgram.step,decoder,branch]
    have hr := restore_value (2*n+1) w c [] (unary a)
    simp only [List.append_nil] at hr
    have hh := hd.trans (Steps.next h1 (Steps.next h2 (Steps.next h3 hr)))
    have hb : n+(a+1)=n+1+bitValue false+a := by simp [bitValue]; omega
    have ht : 4*n+1+(2*(2*n+1)+1+1+1+1)=8*n+7+4*bitValue false := by
      simp [bitValue]; omega
    simpa only [hb,ht,bitValue,Bool.false_eq_true,↓reduceIte,Nat.add_zero,flag] using hh
  | true =>
    have hd := double_success n (a+2) w c [] [true]
    simp only [List.append_nil] at hd
    have h1 : StackProgram.step decoder 9 (regs w c [] (unary (a+2)) (unary (2*n)) [true]) =
        .inr (10,regs w c [] (unary (a+1)) (unary (2*n)) [true]) := by
      simp [StackProgram.step,decoder,unary,List.replicate_succ,branch]
    have h2 : StackProgram.step decoder 10 (regs w c [] (unary (a+1)) (unary (2*n)) [true]) =
        .inr (11,regs w c [] (unary (a+1)) (unary (2*n+1)) [true]) := by
      simp [StackProgram.step,decoder,unary,List.replicate_succ]
    have h3 : StackProgram.step decoder 11 (regs w c [] (unary (a+1)) (unary (2*n+1)) [true]) =
        .inr (12,regs w c [] (unary (a+1)) (unary (2*n+1)) []) := by
      simp [StackProgram.step,decoder,branch]
    have h4 : StackProgram.step decoder 12 (regs w c [] (unary (a+1)) (unary (2*n+1)) []) =
        .inr (13,regs w c [] (unary a) (unary (2*n+1)) []) := by
      simp [StackProgram.step,decoder,unary,List.replicate_succ,branch]
    have h5 : StackProgram.step decoder 13 (regs w c [] (unary a) (unary (2*n+1)) []) =
        .inr (14,regs w c [] (unary a) (unary (2*n+2)) []) := by
      simp [StackProgram.step,decoder,unary,List.replicate_succ]
    have hr := restore_value (2*n+2) w c [] (unary a)
    simp only [List.append_nil] at hr
    have hh := hd.trans (Steps.next h1 (Steps.next h2 (Steps.next h3 (Steps.next h4 (Steps.next h5 hr)))))
    have hb : n+(a+2)=n+1+bitValue true+a := by simp [bitValue]; omega
    have ht : 4*n+1+(2*(2*n+2)+1+1+1+1+1+1)=8*n+7+4*bitValue true := by
      simp [bitValue]; omega
    simpa only [hb,ht,bitValue,↓reduceIte,flag,Nat.add_assoc] using hh

theorem advance_failure (n budget : Nat) (b : Bool) (w c : Word)
    (hbad : budget<n+1+bitValue b) :
    ∃ time out, time≤4*budget+6 ∧
      Exec decoder 5 (regs w c (unary n) (unary budget) [] (flag b)) time (false,out) := by
  by_cases hn : budget<n
  · obtain ⟨out,hh⟩ := double_failure budget (n-budget-1) w c [] (flag b)
    have he : budget+(n-budget-1)+1=n := by omega
    rw [he] at hh
    exact ⟨4*budget+3,out,by omega,hh⟩
  · have hb : bitValue b≤1 := by cases b <;> simp [bitValue]
    have hc : budget=n ∨ budget=n+1 := by omega
    rcases hc with hc | hc
    · subst budget
      have hd := double_success n 0 w c [] (flag b)
      simp only [Nat.add_zero,List.append_nil,List.replicate_zero] at hd
      have h1 : StackProgram.step decoder 9 (regs w c [] [] (unary (2*n)) (flag b)) =
          .inr (17,regs w c [] [] (unary (2*n)) (flag b)) := by
        simp [StackProgram.step,decoder,branch]
      have hh0 : Exec decoder 17 (regs w c [] [] (unary (2*n)) (flag b)) 1
          (false,regs w c [] [] (unary (2*n)) (flag b)) :=
        .halt (by simp [StackProgram.step,decoder])
      have hh := hd.exec (Exec.next h1 hh0)
      exact ⟨4*n+1+2,_,by omega,hh⟩
    · subst budget
      have hbtrue : b=true := by cases b <;> simp_all [bitValue]
      subst b
      have hd := double_success n 1 w c [] [true]
      simp only [List.append_nil] at hd
      have h1 : StackProgram.step decoder 9 (regs w c [] (unary 1) (unary (2*n)) [true]) =
          .inr (10,regs w c [] [] (unary (2*n)) [true]) := by
        simp [StackProgram.step,decoder,unary,branch]
      have h2 : StackProgram.step decoder 10 (regs w c [] [] (unary (2*n)) [true]) =
          .inr (11,regs w c [] [] (unary (2*n+1)) [true]) := by
        simp [StackProgram.step,decoder,unary,List.replicate_succ]
      have h3 : StackProgram.step decoder 11 (regs w c [] [] (unary (2*n+1)) [true]) =
          .inr (12,regs w c [] [] (unary (2*n+1)) []) := by
        simp [StackProgram.step,decoder,branch]
      have h4 : StackProgram.step decoder 12 (regs w c [] [] (unary (2*n+1)) []) =
          .inr (17,regs w c [] [] (unary (2*n+1)) []) := by
        simp [StackProgram.step,decoder,branch]
      have hh0 : Exec decoder 17 (regs w c [] [] (unary (2*n+1)) []) 1
          (false,regs w c [] [] (unary (2*n+1)) []) :=
        .halt (by simp [StackProgram.step,decoder])
      have hh := hd.exec (Exec.next h1 (Exec.next h2 (Exec.next h3 (Exec.next h4 hh0))))
      exact ⟨4*n+1+5,_,by omega,hh⟩

end ConvexUnfolding.CNSVerifier
