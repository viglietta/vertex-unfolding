module

public import ConvexUnfolding.Machines.Arithmetic.BinaryTrimWords
public import ConvexUnfolding.Machines.Arithmetic.BinaryDivideLoop

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Concrete high-zero trimming by reversal, a finite leading-zero scan, and
reversal back. The generic register interface preserves every other word
and proves a linear instruction count on all binary representations.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set branch)

def stripProgram {k : Nat} (j : Fin (k+1)) : Program k (Fin 3) where
  start := 0
  code q := if q=0 then .peek j 2 1 2
    else if q=1 then .pop j 0 0 0
    else .halt true

theorem stripProgram_runs {k : Nat} (j : Fin (k+1)) (bits : Word)
    (r : StackMachine.Registers k) (hr : r j=bits) :
    ∃t, t≤2*bits.length+2 ∧
      Exec (stripProgram j) 0 r t (true,set r j (stripZeros bits)) := by
  induction bits generalizing r with
  | nil =>
    have hs : set r j []=r := by rw [←hr]; exact set_unchanged _ _
    refine ⟨2,by simp,?_⟩
    rw [show stripZeros []=[] from rfl,hs]
    apply Exec.next (q':=2) (r':=r)
    · simp [StackProgram.step,stripProgram,hr,branch]
    · exact .halt (by simp [StackProgram.step,stripProgram])
  | cons b bs ih =>
    cases b
    · obtain ⟨t,ht,he⟩ := ih (set r j bs) (by simp)
      have hpop : StackProgram.step (stripProgram j) 1 r=.inr (0,set r j bs) := by
        simp [StackProgram.step,stripProgram,hr,branch]
      have hpeek : StackProgram.step (stripProgram j) 0 r=.inr (1,r) := by
        simp [StackProgram.step,stripProgram,hr,branch]
      refine ⟨t+2,by simp only [List.length_cons]; omega,?_⟩
      simpa [stripZeros,Nat.add_assoc] using Exec.next hpeek (Exec.next hpop he)
    · have hs : set r j (true::bs)=r := by rw [←hr]; exact set_unchanged _ _
      refine ⟨2,by simp,?_⟩
      rw [show stripZeros (true::bs)=true::bs from rfl,hs]
      apply Exec.next (q':=2) (r':=r)
      · simp [StackProgram.step,stripProgram,hr,branch]
      · exact .halt (by simp [StackProgram.step,stripProgram])

def trimProgram {k : Nat} (src scratch : Fin (k+1)) :=
  seq (transfer src scratch) (seq (stripProgram scratch) (transfer scratch src))

def trimProgramEncoding := (Encoding.fin 3).sum ((Encoding.fin 2).sum (Encoding.fin 3))

/-- Actual canonicalization in at most six times the source bit length
plus six primitive instructions. Every non-source register is preserved. -/
theorem trimProgram_runs {k : Nat} (src scratch : Fin (k+1)) (hne : src≠scratch)
    (r : StackMachine.Registers k) (hempty : r scratch=[]) :
    ∃t, t≤6*(r src).length+6 ∧
      Exec (trimProgram src scratch) (trimProgram src scratch).start r t
        (true,set r src (trim (r src))) := by
  let r₁ := set (set r src []) scratch (r src).reverse
  let r₂ := set r₁ scratch (stripZeros (r src).reverse)
  let r₃ := set (set r₂ scratch []) src (trim (r src))
  have hfirst := exec_transfer src scratch hne r
  have hfirst' : Exec (transfer src scratch) 0 r
      (2*(r src).length+2) (true,r₁) := by simpa [r₁,hempty] using hfirst
  obtain ⟨t,ht,hscan⟩ := stripProgram_runs scratch (r src).reverse r₁ (by simp [r₁])
  have hlast := exec_transfer scratch src hne.symm r₂
  have hlast' : Exec (transfer scratch src) 0 r₂
      (2*(stripZeros (r src).reverse).length+2) (true,r₃) := by
    simpa [r₃,r₂,r₁,trim,hne,hne.symm] using hlast
  have hall := exec_seq (transfer src scratch) _ hfirst'
    (exec_seq (stripProgram scratch) (transfer scratch src) hscan hlast')
  have hlen := stripZeros_length (r src).reverse
  have hout : r₃=set r src (trim (r src)) := by
    funext j
    by_cases hs : j=src
    · subst j
      simp [r₃]
    · by_cases ht : j=scratch
      · subst j
        simp [r₃,r₂,r₁,StackMachine.set,hne.symm,hempty]
      · simp [r₃,r₂,r₁,StackMachine.set,hs,ht]
  rw [hout] at hall
  refine ⟨2*(r src).length+2+(t+(2*(stripZeros (r src).reverse).length+2)),?_,hall⟩
  simp only [List.length_reverse] at ht hlen
  omega

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
