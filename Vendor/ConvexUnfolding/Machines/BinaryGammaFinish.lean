module

public import ConvexUnfolding.Machines.BinaryGammaScan
public import ConvexUnfolding.Machines.GammaLift

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The counted binary decrement and canonicalization that changes gamma's
positive encoded value `n+1` into the actual CUN integer `n`. Register
renaming reuses only the previously proved finite subtraction instructions.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryGamma

open Complexity Complexity.StackProgram Complexity.StackWords BinaryArithmetic
open Complexity.StackMachine (set)
open ConvexUnfolding.CNSVerifier (pull liftProgram lift_exec)

def subEmbedding (i : Fin 7) : Fin 7 :=
  if i=0 then 2 else if i=1 then 3 else if i=2 then 4
  else if i=3 then 0 else if i=4 then 1 else if i=5 then 5 else 6

theorem subEmbedding_injective : Function.Injective subEmbedding := by
  change ∀i j : Fin 7, subEmbedding i=subEmbedding j → i=j
  decide +kernel

theorem subEmbedding_surjective : ∀j : Fin 7, ∃i : Fin 7, subEmbedding i=j := by decide +kernel

theorem sub_pull_injective (r s : Store) (h : pull subEmbedding r=pull subEmbedding s) : r=s := by
  funext j
  obtain ⟨i,rfl⟩ := subEmbedding_surjective j
  exact congrFun h i

def subtraction := liftProgram subEmbedding subtractProgram
def subtractionOutput (r : Store) :=
  set (set (set r number (subtract (r number) (r one))) one []) work []

theorem pull_subtractionOutput (r : Store) :
    pull subEmbedding (subtractionOutput r)=
      binaryResult (pull subEmbedding r) (subtract (r number) (r one)) := by
  change pull subEmbedding
    (set (set (set r (subEmbedding 0) (subtract (r number) (r one)))
      (subEmbedding 1) []) (subEmbedding 2) []) = _
  rw [CNSVerifier.pull_set subEmbedding subEmbedding_injective,
    CNSVerifier.pull_set subEmbedding subEmbedding_injective,
    CNSVerifier.pull_set subEmbedding subEmbedding_injective]
  rfl

theorem subtraction_runs (r : Store) (hw : r work=[]) :
    ∃t, t≤5*((r number).length+(r one).length)+5 ∧
      Exec subtraction subtraction.start r t (true,subtractionOutput r) := by
  obtain ⟨t,ht,he⟩ := subtractProgram_runs (r number) (r one) (pull subEmbedding r) rfl rfl hw
  obtain ⟨out,hout,hpull,_⟩ := lift_exec subEmbedding subEmbedding_injective he r rfl
  have heq : out=subtractionOutput r :=
    sub_pull_injective out (subtractionOutput r) (hpull.trans (pull_subtractionOutput r).symm)
  subst out
  exact ⟨t,ht,hout⟩

def decrementProgram := seq (push one true) (seq subtraction (trimProgram number work))
def decrementProgramEncoding := Encoding.bool.sum (subtractProgramEncoding.sum trimProgramEncoding)

/-- Actual subtraction of one followed by canonical trimming, preserving
the unconsumed source suffix and restoring both work registers. -/
theorem decrement_runs (r : Store) (h1 : r one=[]) (hw : r work=[]) :
    ∃t, t≤11*(r number).length+24 ∧
      Exec decrementProgram decrementProgram.start r t (true,set r number (decrement (r number))) := by
  let r₁ := set r one [true]
  have hpush := exec_push one true r
  have hpush' : Exec (push one true) false r 2 (true,r₁) := by simpa [r₁,h1] using hpush
  obtain ⟨s,hs,hsub⟩ := subtraction_runs r₁ (by simp [r₁,hw])
  have hout : subtractionOutput r₁=set r number (subtract (r number) [true]) := by
    funext j
    by_cases hn : j=number
    · subst j; simp [subtractionOutput,r₁]
    · by_cases ho : j=one
      · subst j; simp [subtractionOutput,r₁,h1]
      · by_cases ht : j=work
        · subst j; simp [subtractionOutput,r₁,hw]
        · simp [subtractionOutput,r₁,StackMachine.set,hn,ho,ht]
  rw [hout] at hsub
  have hs' : s≤5*(r number).length+10 := by simpa [r₁,Nat.mul_add] using hs
  obtain ⟨t,ht,htrim⟩ := trimProgram_runs number work (by decide)
    (set r number (subtract (r number) [true])) (by simpa using hw)
  have hlen := subtract_length (r number) [true]
  have ht' : t≤6*(subtract (r number) [true]).length+6 := by simpa using ht
  have htrim' : Exec (trimProgram number work) (trimProgram number work).start
      (set r number (subtract (r number) [true])) t
      (true,set r number (decrement (r number))) := by simpa [decrement] using htrim
  refine ⟨2+(s+t),?_,exec_seq _ _ hpush' (exec_seq _ _ hsub htrim')⟩
  simp only [List.length_cons,List.length_nil] at hlen
  omega

end ConvexUnfolding.TargetRuntime.BinaryGamma
