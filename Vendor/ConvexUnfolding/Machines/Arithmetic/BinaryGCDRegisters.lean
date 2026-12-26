module

public import ConvexUnfolding.Machines.Arithmetic.BinaryGCDWords
public import ConvexUnfolding.Machines.Arithmetic.BinaryTrim
public import ConvexUnfolding.Machines.Arithmetic.BinaryDivideProgram

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The concrete Euclid register update after division: trim the remainder,
discard the quotient, and move `(divisor,remainder)` back to the two input
registers while clearing every scratch register. All transfers are counted.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic.GCD

open Complexity Complexity.StackProgram Complexity.StackWords Division
open Complexity.StackMachine (set)

def restore := seq (trimProgram remainderReg sourceReg)
  (seq (clear quotientReg)
    (seq (transfer divisorReg scanReg)
      (seq (transfer scanReg sourceReg)
        (seq (transfer remainderReg scanReg) (transfer scanReg divisorReg)))))

def restoreEncoding := trimProgramEncoding.sum
  (Encoding.bool.sum ((Encoding.fin 3).sum
    ((Encoding.fin 3).sum ((Encoding.fin 3).sum (Encoding.fin 3)))))

/-- Exact register restoration after the real division calculation.
The initial seven-register state is completely determined by these
ordinary input facts, which division itself establishes. -/
theorem restore_runs (r : Store) (d rem q : Word) (hc : Clean r)
    (hd : r divisorReg=d) (hr : r remainderReg=rem) (hq : r quotientReg=q)
    (hs : r scanReg=[]) :
    ∃t, t≤6*rem.length+q.length+4*d.length+4*(trim rem).length+16 ∧
      Exec restore restore.start r t (true,StackPair.unpacked d (trim rem)) := by
  let r₁ := set r remainderReg (trim rem)
  let r₂ := set r₁ quotientReg []
  let r₃ := set (set r₂ divisorReg []) scanReg d.reverse
  let r₄ := set (set r₃ scanReg []) sourceReg d
  let r₅ := set (set r₄ remainderReg []) scanReg (trim rem).reverse
  let r₆ := set (set r₅ scanReg []) divisorReg (trim rem)
  obtain ⟨t,ht,he⟩ := trimProgram_runs remainderReg sourceReg (by decide) r hc.1
  have he' : Exec (trimProgram remainderReg sourceReg) (trimProgram remainderReg sourceReg).start
      r t (true,r₁) := by simpa only [hr] using he
  have ht' : t≤6*rem.length+6 := by simpa only [hr] using ht
  have h₂ := exec_clear quotientReg r₁
  have h₂' : Exec (clear quotientReg) false r₁ (q.length+2) (true,r₂) := by
    simpa [r₂,r₁,hq] using h₂
  have h₃ := exec_transfer divisorReg scanReg (by decide) r₂
  have h₃' : Exec (transfer divisorReg scanReg) 0 r₂ (2*d.length+2) (true,r₃) := by
    simpa [r₃,r₂,r₁,hd,hs] using h₃
  have h₄ := exec_transfer scanReg sourceReg (by decide) r₃
  have h₄' : Exec (transfer scanReg sourceReg) 0 r₃ (2*d.length+2) (true,r₄) := by
    simpa [r₄,r₃,r₂,r₁,hc.1] using h₄
  have h₅ := exec_transfer remainderReg scanReg (by decide) r₄
  have h₅' : Exec (transfer remainderReg scanReg) 0 r₄
      (2*(trim rem).length+2) (true,r₅) := by
    simpa [r₅,r₄,r₃,r₂,r₁] using h₅
  have h₆ := exec_transfer scanReg divisorReg (by decide) r₅
  have h₆' : Exec (transfer scanReg divisorReg) 0 r₅
      (2*(trim rem).length+2) (true,r₆) := by
    simpa [r₆,r₅,r₄,r₃] using h₆
  have hout : r₆=StackPair.unpacked d (trim rem) := by
    funext j
    have hcases : ∀j : Fin 7, j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6 := by decide +kernel
    rcases hcases j with h|h|h|h|h|h|h
    all_goals subst j
    all_goals simp [r₆,r₅,r₄,r₃,r₂,r₁,StackPair.unpacked,StackPair.input,
      StackPair.certificate,hc.2.1,hc.2.2]
  have hall := exec_seq _ _ he' (exec_seq _ _ h₂'
    (exec_seq _ _ h₃' (exec_seq _ _ h₄' (exec_seq _ _ h₅' h₆'))))
  rw [hout] at hall
  refine ⟨t+(q.length+2+(2*d.length+2+(2*d.length+2+
    (2*(trim rem).length+2+(2*(trim rem).length+2))))),by omega,hall⟩

end ConvexUnfolding.TargetRuntime.BinaryArithmetic.GCD
