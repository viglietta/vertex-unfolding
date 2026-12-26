module

public import ConvexUnfolding.Machines.RationalIncrement
public import ConvexUnfolding.Machines.Arithmetic.BinaryGCDLoop

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Actual gcd invocation in seven disjoint work registers. The parsed source,
sign, numerator and denominator fields are preserved throughout. All copies
and the exact proved Euclid instruction bound are included.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryRational

open Complexity Complexity.StackProgram Complexity.StackWords BinaryArithmetic
open Complexity.StackMachine (set)
open ConvexUnfolding.CNSVerifier (pull liftProgram lift_exec Frame)

def gcdEmbedding (i : Fin 7) : Fin 14 :=
  if i=0 then 7 else if i=1 then 8 else if i=2 then 9
  else if i=3 then 10 else if i=4 then 11 else if i=5 then 12 else 13

theorem gcdEmbedding_injective : Function.Injective gcdEmbedding := by
  change ∀i j : Fin 7, gcdEmbedding i=gcdEmbedding j → i=j
  decide +kernel

def gcdCore := liftProgram gcdEmbedding GCD.gcdProgram
def gcdCall := seq (copy numerator (7:Fin 14) temp)
  (seq (copy denominator (8:Fin 14) temp) gcdCore)
def gcdCallEncoding := copyMapEncoding.sum (copyMapEncoding.sum GCD.gcdProgramEncoding)
def gcdCallBound (B : Nat) := 5*B+12+GCD.gcdBound B
def GcdVacant (r : Store) := ∀j : Fin 14, 7≤j.val → r j=[]

theorem gcdCall_runs (B : Nat) (r : Store) (ht : r temp=[]) (hv : GcdVacant r)
    (hlen : (r numerator).length+(r denominator).length≤B) :
    ∃t out, t≤gcdCallBound B ∧ Exec gcdCall gcdCall.start r t (true,out) ∧
      out 7=gcdWords (r numerator) (r denominator) ∧
      (∀j : Fin 14, j.val<7 → out j=r j) := by
  let r₁ := set r (7:Fin 14) (r numerator)
  let r₂ := set r₁ (8:Fin 14) (r denominator)
  have h7 := hv 7 (by decide)
  have h8 := hv 8 (by decide)
  have h9 := hv 9 (by decide)
  have h10 := hv 10 (by decide)
  have h11 := hv 11 (by decide)
  have h12 := hv 12 (by decide)
  have h13 := hv 13 (by decide)
  have hcopy1 := exec_copy numerator (7:Fin 14) temp (by decide) (by decide) (by decide) r ht
  have hcopy1' : Exec (copy numerator (7:Fin 14) temp) (.inl false) r
      (5*(r numerator).length+6) (true,r₁) := by simpa [r₁,h7] using hcopy1
  have hcopy2 := exec_copy denominator (8:Fin 14) temp (by decide) (by decide) (by decide)
    r₁ (by simpa [r₁] using ht)
  have hcopy2' : Exec (copy denominator (8:Fin 14) temp) (.inl false) r₁
      (5*(r denominator).length+6) (true,r₂) := by simpa [r₂,r₁,h8] using hcopy2
  have hstart : pull gcdEmbedding r₂=StackPair.unpacked (r numerator) (r denominator) := by
    funext i
    have hcases : ∀i : Fin 7, i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by decide +kernel
    rcases hcases i with h|h|h|h|h|h|h
    all_goals subst i
    all_goals simp [pull,gcdEmbedding,r₂,r₁,StackPair.unpacked,StackPair.input,
      StackPair.certificate,h9,h10,h11,h12,h13]
  obtain ⟨t,low,htime,he,hresult⟩ := GCD.gcd_unpacked B (r numerator) (r denominator) hlen
  obtain ⟨out,hout,hpull,hframe⟩ := lift_exec gcdEmbedding gcdEmbedding_injective he r₂ hstart
  have hresult' : out 7=gcdWords (r numerator) (r denominator) := by
    have hh : out 7=low 0 := congrFun hpull 0
    exact hh.trans hresult
  refine ⟨5*(r numerator).length+6+(5*(r denominator).length+6+t),out,?_,
    exec_seq _ _ hcopy1' (exec_seq _ _ hcopy2' hout),hresult',?_⟩
  · unfold gcdCallBound
    omega
  · intro j hj
    have hne : ∀i : Fin 7, gcdEmbedding i≠j := by
      intro i hi
      have hb : ∀i : Fin 7, 7≤(gcdEmbedding i).val := by decide +kernel
      have hh := hb i
      rw [hi] at hh
      omega
    have hh := hframe j hne
    have hj7 : j≠7 := by intro h; subst j; omega
    have hj8 : j≠8 := by intro h; subst j; omega
    simpa [r₂,r₁,StackMachine.set,hj7,hj8] using hh

end ConvexUnfolding.TargetRuntime.BinaryRational
