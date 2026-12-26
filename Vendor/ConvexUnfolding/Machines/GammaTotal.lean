module

public import ConvexUnfolding.Machines.GammaExecution
import Lean.Elab.Tactic.Omega

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

All-input totality and exact output of the bounded literal gamma decoder.
-/

@[expose] public section

namespace ConvexUnfolding.CNSVerifier

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (Registers set branch)
open ConvexUnfolding.BinaryTarget (bitValue)
open ConvexUnfolding.MachineCounting.Serializer (Steps)

def DecodeResult (bound : Nat) (expected : Option (Nat × Word))
    (decision : Bool) (out : Store) : Prop :=
  match expected with
  | none => decision=false
  | some (n,tail) => decision=true ∧ out=regs tail [] (unary n) (unary (bound-n)) [] []

def stepCost (bound : Nat) : Nat := 8*bound+20

theorem read_next (b : Bool) (bits c v budget : Word) :
    Steps decoder 3 (regs (b::bits) c v budget [] []) (1+bitValue b) 5
      (regs bits c v budget [] (flag b)) := by
  cases b with
  | false =>
    apply Steps.next (q' := 5) (r' := regs bits c v budget [] [])
    · simp [StackProgram.step,decoder,branch]
    · exact Steps.refl
  | true =>
    apply Steps.next (q' := 4) (r' := regs bits c v budget [] [])
    · simp [StackProgram.step,decoder,branch]
    · apply Steps.next (q' := 5) (r' := regs bits c v budget [] [true])
      · simp [StackProgram.step,decoder]
      · exact Steps.refl

theorem readBounded_runs (bound k n : Nat) (bits : Word) (hn : n≤bound) :
    ∃ time decision out, time≤(k+1)*stepCost bound ∧
      Exec decoder 2 (regs bits (unary k) (unary n) (unary (bound-n)) [] [])
        time (decision,out) ∧ DecodeResult bound (readBounded bound k n bits) decision out := by
  induction k generalizing n bits with
  | zero =>
    have h1 : StackProgram.step decoder 2 (regs bits [] (unary n) (unary (bound-n)) [] []) =
        .inr (16,regs bits [] (unary n) (unary (bound-n)) [] []) := by
      simp [StackProgram.step,decoder,branch]
    refine ⟨2,true,regs bits [] (unary n) (unary (bound-n)) [] [],?_,?_,?_⟩
    · simp [stepCost]
    · exact Exec.next h1 (.halt (by simp [StackProgram.step,decoder]))
    · exact ⟨rfl,rfl⟩
  | succ k ih =>
    have hcounter : StackProgram.step decoder 2
        (regs bits (unary (k+1)) (unary n) (unary (bound-n)) [] []) =
        .inr (3,regs bits (unary k) (unary n) (unary (bound-n)) [] []) := by
      simp [StackProgram.step,decoder,unary,List.replicate_succ,branch]
    cases bits with
    | nil =>
      have hread : StackProgram.step decoder 3
          (regs [] (unary k) (unary n) (unary (bound-n)) [] []) =
          .inr (17,regs [] (unary k) (unary n) (unary (bound-n)) [] []) := by
        simp [StackProgram.step,decoder,branch]
      refine ⟨3,false,regs [] (unary k) (unary n) (unary (bound-n)) [] [],?_,?_,rfl⟩
      · simp only [Nat.add_mul,Nat.one_mul]
        unfold stepCost
        omega
      · exact Exec.next hcounter (Exec.next hread (.halt (by simp [StackProgram.step,decoder])))
    | cons b bits =>
      have hbit : bitValue b≤1 := by cases b <;> simp [bitValue]
      have hp := Steps.next hcounter (read_next b bits (unary k) (unary n) (unary (bound-n)))
      by_cases hb : 2*n+1+bitValue b≤bound
      · obtain ⟨time,decision,out,ht,hr,hs⟩ := ih (2*n+1+bitValue b) bits hb
        have ha := advance_success n (bound-(2*n+1+bitValue b)) b bits (unary k)
        have hbudget : n+1+bitValue b+(bound-(2*n+1+bitValue b))=bound-n := by omega
        rw [hbudget] at ha
        have hh := (hp.trans ha).exec hr
        refine ⟨(1+bitValue b+1)+(8*n+7+4*bitValue b)+time,decision,out,?_,hh,?_⟩
        · have hc : (1+bitValue b+1)+(8*n+7+4*bitValue b)≤stepCost bound := by
            unfold stepCost
            omega
          simp only [Nat.add_mul,Nat.one_mul] at ht ⊢
          omega
        · simpa only [readBounded,hb,↓reduceIte] using hs
      · have hbad : bound-n<n+1+bitValue b := by omega
        obtain ⟨time,out,ht,hr⟩ := advance_failure n (bound-n) b bits (unary k) hbad
        have hh := hp.exec hr
        refine ⟨(1+bitValue b+1)+time,false,out,?_,hh,?_⟩
        · have hc : (1+bitValue b+1)+time≤stepCost bound := by
            unfold stepCost
            omega
          simp only [Nat.add_mul,Nat.one_mul]
          omega
        · simp [DecodeResult,readBounded,hb]

theorem scanBounded_runs (bound zeros : Nat) (bits : Word) :
    ∃ time decision out,
      time≤2*bits.length+2+(zeros+bits.length+1)*stepCost bound ∧
      Exec decoder 0 (regs bits (unary zeros) [] (unary bound) [] []) time (decision,out) ∧
      DecodeResult bound (scanBounded bound zeros bits) decision out := by
  induction bits generalizing zeros with
  | nil =>
    have hp : StackProgram.step decoder 0 (regs [] (unary zeros) [] (unary bound) [] []) =
        .inr (17,regs [] (unary zeros) [] (unary bound) [] []) := by
      simp [StackProgram.step,decoder,branch]
    refine ⟨2,false,regs [] (unary zeros) [] (unary bound) [] [],?_,?_,rfl⟩
    · simp
    · exact Exec.next hp (.halt (by simp [StackProgram.step,decoder]))
  | cons b bits ih =>
    cases b with
    | false =>
      obtain ⟨time,decision,out,ht,hr,hs⟩ := ih (zeros+1)
      have h1 : StackProgram.step decoder 0
          (regs (false::bits) (unary zeros) [] (unary bound) [] []) =
          .inr (1,regs bits (unary zeros) [] (unary bound) [] []) := by
        simp [StackProgram.step,decoder,branch]
      have h2 : StackProgram.step decoder 1 (regs bits (unary zeros) [] (unary bound) [] []) =
          .inr (0,regs bits (unary (zeros+1)) [] (unary bound) [] []) := by
        simp [StackProgram.step,decoder,unary,List.replicate_succ]
      refine ⟨time+1+1,decision,out,?_,Exec.next h1 (Exec.next h2 hr),hs⟩
      · simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul] at ht ⊢
        omega
    | true =>
      obtain ⟨time,decision,out,ht,hr,hs⟩ := readBounded_runs bound zeros 0 bits (by omega)
      simp only [Nat.sub_zero,List.replicate_zero] at hr
      have hp : StackProgram.step decoder 0
          (regs (true::bits) (unary zeros) [] (unary bound) [] []) =
          .inr (2,regs bits (unary zeros) [] (unary bound) [] []) := by
        simp [StackProgram.step,decoder,branch]
      refine ⟨time+1,decision,out,?_,Exec.next hp hr,hs⟩
      · simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul] at ht ⊢
        omega

theorem decodeBounded_runs (bound : Nat) (bits : Word) :
    ∃ time decision out,
      time≤2*bits.length+2+(bits.length+1)*stepCost bound ∧
      Exec decoder 0 (regs bits [] [] (unary bound) [] []) time (decision,out) ∧
      DecodeResult bound (decodeBounded bound bits) decision out := by
  simpa only [Nat.zero_add,List.replicate_zero,decodeBounded] using scanBounded_runs bound 0 bits

end ConvexUnfolding.CNSVerifier
