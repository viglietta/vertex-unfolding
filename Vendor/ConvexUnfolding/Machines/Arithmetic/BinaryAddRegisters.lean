module

public import ConvexUnfolding.Machines.Arithmetic.BinaryAdd
public import ConvexUnfolding.Machines.GammaLift

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

A proved register permutation reuses the frozen binary adder in a
shift-and-add multiplier. The imported lift theorem is generic exact-time
instruction simulation; no gamma-decoder instruction is executed here.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (Registers set)
open ConvexUnfolding.CNSVerifier (pull liftProgram lift_exec)

abbrev factorReg : Fin 7 := 0
abbrev bitsReg : Fin 7 := 1
abbrev accumulatorReg : Fin 7 := 2
abbrev copyReg : Fin 7 := 3
abbrev tempReg : Fin 7 := 4
abbrev workReg : Fin 7 := 5
attribute [simp] factorReg bitsReg accumulatorReg copyReg tempReg workReg

/-- The adder's three active registers become a copied multiplicand,
the accumulator and a temporary output stack. All other slots are permuted. -/
def addEmbedding (i : Fin 7) : Fin 7 :=
  if i=0 then 3 else if i=1 then 2 else if i=2 then 4
  else if i=3 then 0 else if i=4 then 1 else i

theorem addEmbedding_injective : Function.Injective addEmbedding := by
  change ∀i j : Fin 7, addEmbedding i=addEmbedding j → i=j
  decide +kernel
theorem addEmbedding_surjective : ∀j : Fin 7, ∃i : Fin 7, addEmbedding i=j := by decide +kernel

theorem add_pull_injective (r s : Store) (h : pull addEmbedding r=pull addEmbedding s) : r=s := by
  funext j
  obtain ⟨i,rfl⟩ := addEmbedding_surjective j
  exact congrFun h i

def liftedAdder := liftProgram addEmbedding addProgram

def liftedAddResult (r : Store) : Store :=
  set (set (set r copyReg (add (r copyReg) (r accumulatorReg))) accumulatorReg []) tempReg []

theorem pull_liftedAddResult (r : Store) :
    pull addEmbedding (liftedAddResult r)=
      addResult (pull addEmbedding r) (r copyReg) (r accumulatorReg) := by
  change pull addEmbedding
      (set (set (set r (addEmbedding 0) (add (r copyReg) (r accumulatorReg)))
        (addEmbedding 1) []) (addEmbedding 2) []) = _
  rw [CNSVerifier.pull_set addEmbedding addEmbedding_injective,
    CNSVerifier.pull_set addEmbedding addEmbedding_injective,
    CNSVerifier.pull_set addEmbedding addEmbedding_injective]
  rfl

/-- Exact unchanged instruction budget under the register permutation. -/
theorem liftedAdder_runs (r : Store) (ht : r tempReg=[]) :
    ∃time, time≤5*((r copyReg).length+(r accumulatorReg).length)+8 ∧
      Exec liftedAdder liftedAdder.start r time (true,liftedAddResult r) := by
  obtain ⟨time,hbound,he⟩ := addProgram_runs (r copyReg) (r accumulatorReg)
    (pull addEmbedding r) rfl rfl ht
  obtain ⟨out,hout,hpull,_⟩ := lift_exec addEmbedding addEmbedding_injective he r rfl
  have heq : out=liftedAddResult r :=
    add_pull_injective out (liftedAddResult r) (hpull.trans (pull_liftedAddResult r).symm)
  subst out
  exact ⟨time,hbound,hout⟩

/-- Add the preserved multiplicand to the accumulator. Each copy and each
reversal is a previously proved finite one-bit stack program. -/
def accumulate := seq (copy factorReg copyReg workReg)
  (seq liftedAdder (seq (transfer copyReg tempReg) (transfer tempReg accumulatorReg)))

def accumulateEncoding := copyMapEncoding.sum
  (addProgramEncoding.sum ((Encoding.fin 3).sum (Encoding.fin 3)))

def accumulated (r : Store) : Store := set r accumulatorReg (add (r factorReg) (r accumulatorReg))

/-- The multiplicand, multiplier and all other registers are preserved.
Only the accumulator changes, with a proved linear bit-operation budget. -/
theorem accumulate_runs (r : Store)
    (hc : r copyReg=[]) (ht : r tempReg=[]) (hw : r workReg=[]) :
    ∃time, time≤14*(r factorReg).length+9*(r accumulatorReg).length+22 ∧
      Exec accumulate accumulate.start r time (true,accumulated r) := by
  let r₁ := set r copyReg (r factorReg)
  have hcopy := exec_copy factorReg copyReg workReg (by decide) (by decide) (by decide) r hw
  have hcopy' : Exec (copy factorReg copyReg workReg) (.inl false) r
      (5*(r factorReg).length+6) (true,r₁) := by simpa only [hc,List.length_nil,Nat.zero_add] using hcopy
  obtain ⟨t,htime,hadd⟩ := liftedAdder_runs r₁ (by simp [r₁,ht])
  let r₂ := liftedAddResult r₁
  let r₃ := set (set r₂ copyReg []) tempReg ((r₂ copyReg).reverse++r₂ tempReg)
  have hfirst := exec_transfer copyReg tempReg (by decide) r₂
  have hsecond := exec_transfer tempReg accumulatorReg (by decide) r₃
  have hlen2 : (r₂ copyReg).length=(add (r factorReg) (r accumulatorReg)).length := by
    simp [r₂,r₁,liftedAddResult]
  have hlen3 : (r₃ tempReg).length=(add (r factorReg) (r accumulatorReg)).length := by
    simp [r₃,r₂,r₁,liftedAddResult]
  have hresult : set (set r₃ tempReg []) accumulatorReg
      ((r₃ tempReg).reverse++r₃ accumulatorReg)=accumulated r := by
    funext j
    by_cases hj : j=accumulatorReg
    · subst j; simp [r₃,r₂,r₁,liftedAddResult,accumulated]
    · by_cases hjc : j=copyReg
      · subst j; simp [r₃,r₂,r₁,liftedAddResult,accumulated,hc]
      · by_cases hjt : j=tempReg
        · subst j; simp [r₃,r₂,r₁,liftedAddResult,accumulated,ht]
        · simp [r₃,r₂,r₁,liftedAddResult,accumulated,StackMachine.set,hj,hjc,hjt]
  rw [hresult,hlen3] at hsecond
  rw [hlen2] at hfirst
  have hall := exec_seq (copy factorReg copyReg workReg) _ hcopy'
    (exec_seq liftedAdder _ hadd (exec_seq (transfer copyReg tempReg)
      (transfer tempReg accumulatorReg) hfirst hsecond))
  have hlen := add_length (r factorReg) (r accumulatorReg)
  simp [r₁] at htime
  change t≤5*((r factorReg).length+(r accumulatorReg).length)+8 at htime
  exact ⟨5*(r factorReg).length+6+(t+((2*(add (r factorReg) (r accumulatorReg)).length+2)+
    (2*(add (r factorReg) (r accumulatorReg)).length+2))),by omega,hall⟩

end ConvexUnfolding.TargetRuntime.BinaryArithmetic
