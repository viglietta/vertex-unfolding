module

public import ConvexUnfolding.Machines.RationalRegisters
public import ConvexUnfolding.Machines.Arithmetic.BinaryAdd

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Actual copied binary denominator increment. This computes the CUN
denominator-minus-one field plus one using the proved finite adder,
preserving the source, sign and both original parsed fields.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryRational

open Complexity Complexity.StackProgram Complexity.StackWords BinaryArithmetic
open Complexity.StackMachine (set)
open ConvexUnfolding.CNSVerifier (pull liftProgram lift_exec Frame)

def addEmbedding (i : Fin 7) : Fin 14 := ⟨i.val+4,by have := i.isLt; omega⟩

theorem addEmbedding_injective : Function.Injective addEmbedding := by
  intro i j h
  apply Fin.ext
  have hh := congrArg Fin.val h
  simp only [addEmbedding] at hh
  omega

def addition := liftProgram addEmbedding addProgram
def additionOutput (r : Store) :=
  set (set (set r denominator (add (r denominator) (r temp))) temp []) count []

theorem pull_additionOutput (r : Store) :
    pull addEmbedding (additionOutput r)=
      addResult (pull addEmbedding r) (r denominator) (r temp) := by
  change pull addEmbedding
    (set (set (set r (addEmbedding 0) (add (r denominator) (r temp)))
      (addEmbedding 1) []) (addEmbedding 2) []) = _
  rw [CNSVerifier.pull_set _ addEmbedding_injective,CNSVerifier.pull_set _ addEmbedding_injective,
    CNSVerifier.pull_set _ addEmbedding_injective]
  rfl

theorem frame_additionOutput (r : Store) : Frame addEmbedding r (additionOutput r) := by
  exact (CNSVerifier.frame_set addEmbedding r 0 (add (r denominator) (r temp))).trans
    ((CNSVerifier.frame_set addEmbedding
      (set r denominator (add (r denominator) (r temp))) 1 []).trans
      (CNSVerifier.frame_set addEmbedding
        (set (set r denominator (add (r denominator) (r temp))) temp []) 2 []))

theorem addition_runs (r : Store) (hc : r count=[]) :
    ∃t, t≤5*((r denominator).length+(r temp).length)+8 ∧
      Exec addition addition.start r t (true,additionOutput r) := by
  obtain ⟨t,ht,he⟩ := addProgram_runs (r denominator) (r temp) (pull addEmbedding r) rfl rfl hc
  obtain ⟨out,hout,hpull,hframe⟩ := lift_exec addEmbedding addEmbedding_injective he r rfl
  have heq : out=additionOutput r := pull_frame_eq addEmbedding r out (additionOutput r)
    (hpull.trans (pull_additionOutput r).symm) hframe (frame_additionOutput r)
  subst out
  exact ⟨t,ht,hout⟩

def increment := seq (copy denominatorMinusOne denominator temp) (seq (push temp true) addition)
def incrementEncoding := copyMapEncoding.sum (Encoding.bool.sum addProgramEncoding)
def denominatorWord (q : Code) := add q.denominatorMinusOne [true]

theorem denominatorWord_value (q : Code) : value (denominatorWord q)=value q.denominatorMinusOne+1 := by
  simp [denominatorWord,add_value,value,bit]

theorem denominatorWord_length (q : Code) :
    (denominatorWord q).length≤q.denominatorMinusOne.length+2 := by
  simpa [denominatorWord] using add_length q.denominatorMinusOne [true]

theorem increment_runs (r : Store) (hd : r denominator=[]) (ht : r temp=[]) (hc : r count=[]) :
    ∃t, t≤10*(r denominatorMinusOne).length+21 ∧
      Exec increment increment.start r t
        (true,set r denominator (add (r denominatorMinusOne) [true])) := by
  let r₁ := set r denominator (r denominatorMinusOne)
  let r₂ := set r₁ temp [true]
  have hcopy := exec_copy denominatorMinusOne denominator temp (by decide) (by decide) (by decide) r ht
  have hcopy' : Exec (copy denominatorMinusOne denominator temp) (.inl false) r
      (5*(r denominatorMinusOne).length+6) (true,r₁) := by simpa [r₁,hd] using hcopy
  have hpush := exec_push temp true r₁
  have hpush' : Exec (push temp true) false r₁ 2 (true,r₂) := by simpa [r₂,r₁,ht] using hpush
  obtain ⟨t,hbound,he⟩ := addition_runs r₂ (by simpa [r₂,r₁] using hc)
  have hbound' : t≤5*(r denominatorMinusOne).length+13 := by
    simpa [r₂,r₁,Nat.mul_add] using hbound
  have hout : additionOutput r₂=set r denominator (add (r denominatorMinusOne) [true]) := by
    funext j
    by_cases h4 : j=denominator <;> by_cases h5 : j=temp <;> by_cases h6 : j=count <;>
      simp [additionOutput,r₂,r₁,StackMachine.set,h4,h5,h6,ht,hc]
  rw [hout] at he
  exact ⟨5*(r denominatorMinusOne).length+6+(2+t),by omega,
    exec_seq _ _ hcopy' (exec_seq _ _ hpush' he)⟩

end ConvexUnfolding.TargetRuntime.BinaryRational
