module

public import ConvexUnfolding.Machines.Arithmetic.BinaryDivideLoop

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The concrete counted output framing for binary quotient and remainder.
Only the quotient word length is represented in unary, as required by the
registered framework's existing `pairWords` format. Numeric operands and
results remain binary throughout.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic.Division

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set)

def pack := seq (length quotientReg firstCopyReg secondCopyReg)
  (seq (copy remainderReg sourceReg secondCopyReg)
    (seq (transfer quotientReg secondCopyReg)
      (seq (transfer secondCopyReg sourceReg)
        (seq (push sourceReg false) (transfer firstCopyReg sourceReg)))))

def packEncoding := copyMapEncoding.sum
  (copyMapEncoding.sum ((Encoding.fin 3).sum
    ((Encoding.fin 3).sum (Encoding.bool.sum (Encoding.fin 3)))))

/-- The actual finite framing program writes the existing pair encoding,
with an exact cost linear in the two result word lengths. -/
theorem pack_runs (r : Store) (hc : Clean r) :
    ∃out, Exec pack pack.start r
      (11*(r quotientReg).length+5*(r remainderReg).length+20) (true,out) ∧
      out sourceReg=pairWords (r quotientReg) (r remainderReg) := by
  let r₁ := set r firstCopyReg (List.replicate (r quotientReg).length true)
  let r₂ := set r₁ sourceReg (r remainderReg)
  let r₃ := set (set r₂ quotientReg []) secondCopyReg (r quotientReg).reverse
  let r₄ := set (set r₃ secondCopyReg []) sourceReg (r quotientReg++r remainderReg)
  let r₅ := set r₄ sourceReg (false::(r quotientReg++r remainderReg))
  let r₆ := set (set r₅ firstCopyReg []) sourceReg
    (List.replicate (r quotientReg).length true++false::(r quotientReg++r remainderReg))
  have h₁ := exec_length quotientReg firstCopyReg secondCopyReg
    (by decide) (by decide) (by decide) r hc.2.2
  have h₁' : Exec (length quotientReg firstCopyReg secondCopyReg)
      (.inl false) r (5*(r quotientReg).length+6) (true,r₁) := by
    simpa [r₁,hc.2.1] using h₁
  have hs₁ : r₁ secondCopyReg=[] := by simp [r₁,hc.2.2]
  have h₂ := exec_copy remainderReg sourceReg secondCopyReg
    (by decide) (by decide) (by decide) r₁ hs₁
  have h₂' : Exec (copy remainderReg sourceReg secondCopyReg)
      (.inl false) r₁ (5*(r remainderReg).length+6) (true,r₂) := by
    simpa [r₁,r₂,hc.1] using h₂
  have h₃ := exec_transfer quotientReg secondCopyReg (by decide) r₂
  have h₃' : Exec (transfer quotientReg secondCopyReg) 0 r₂
      (2*(r quotientReg).length+2) (true,r₃) := by
    simpa [r₂,r₁,r₃,hc.2.2] using h₃
  have h₄ := exec_transfer secondCopyReg sourceReg (by decide) r₃
  have h₄' : Exec (transfer secondCopyReg sourceReg) 0 r₃
      (2*(r quotientReg).length+2) (true,r₄) := by
    simpa [r₄,r₃,r₂,r₁] using h₄
  have h₅ := exec_push sourceReg false r₄
  have h₅' : Exec (push sourceReg false) false r₄ 2 (true,r₅) := by
    simpa [r₅,r₄] using h₅
  have h₆ := exec_transfer firstCopyReg sourceReg (by decide) r₅
  have h₆' : Exec (transfer firstCopyReg sourceReg) 0 r₅
      (2*(r quotientReg).length+2) (true,r₆) := by
    simpa [r₆,r₅,r₄,r₃,r₂,r₁] using h₆
  have he := exec_seq _ _ h₁' (exec_seq _ _ h₂'
    (exec_seq _ _ h₃' (exec_seq _ _ h₄' (exec_seq _ _ h₅' h₆'))))
  refine ⟨r₆,?_,by simp [r₆,pairWords]⟩
  change Exec pack (.inl (.inl false)) r _ (true,r₆)
  have ht : 11*(r quotientReg).length+5*(r remainderReg).length+20 =
      5*(r quotientReg).length+6+(5*(r remainderReg).length+6+
        (2*(r quotientReg).length+2+(2*(r quotientReg).length+2+
          (2+(2*(r quotientReg).length+2))))) := by omega
  rw [ht]
  exact he

end ConvexUnfolding.TargetRuntime.BinaryArithmetic.Division
