module

public import ConvexUnfolding.Machines.RationalRegisters

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Actual sign and two-gamma field parser, with exact successful registers
and all-word failure/runtime semantics. Previously parsed fields remain
outside the second gamma decoder's register image.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryRational

open Complexity Complexity.StackProgram Complexity.StackWords BinaryArithmetic
open Complexity.StackMachine (set branch)

def readSign : Program 13 (Fin 5) where
  start := 0
  code q := if q=0 then .pop source 3 1 2
    else if q=1 then .push signReg false 4
    else if q=2 then .push signReg true 4
    else if q=3 then .halt false
    else .halt true

def signStore (sign : Bool) (bits : Word) := set (initial bits) signReg [sign]

theorem initial_pop (b : Bool) (bits : Word) : set (initial (b::bits)) source bits=initial bits := by
  funext j
  by_cases hj : j=source <;> simp [initial,StackMachine.set,hj]

theorem readSign_cons (b : Bool) (bits : Word) :
    Exec readSign readSign.start (initial (b::bits)) 3 (true,signStore b bits) := by
  cases b
  · apply Exec.next (q':=1) (r':=initial bits)
    · simp [StackProgram.step,readSign,initial,branch,initial_pop]
    · apply Exec.next (q':=4) (r':=signStore false bits)
      · simp [StackProgram.step,readSign,signStore,initial]
      · exact .halt (by simp [StackProgram.step,readSign])
  · apply Exec.next (q':=2) (r':=initial bits)
    · simp [StackProgram.step,readSign,initial,branch,initial_pop]
    · apply Exec.next (q':=4) (r':=signStore true bits)
      · simp [StackProgram.step,readSign,signStore,initial]
      · exact .halt (by simp [StackProgram.step,readSign])

theorem readSign_nil : Exec readSign readSign.start (initial []) 2 (false,initial []) := by
  apply Exec.next (q':=3) (r':=initial [])
  · simp [StackProgram.step,readSign,initial,branch]
    funext j
    simp [StackMachine.set,initial]
  · exact .halt (by simp [StackProgram.step,readSign])

theorem fields_of_gammas (b : Bool) (bits n rest d tail : Word) :
    gammaStore (gammaStore (signStore b bits) false n rest) true d tail=fields ⟨b,n,d⟩ tail := by
  funext j
  by_cases h0 : j=source <;> by_cases h1 : j=signReg <;>
    by_cases h2 : j=numerator <;> by_cases h3 : j=denominatorMinusOne <;> by_cases h6 : j=count <;>
    simp [gammaStore,numberSlot,signStore,fields,initial,StackMachine.set,h0,h1,h2,h3,h6]

def readFields := seq readSign (seq (gamma false) (gamma true))
def readFieldsEncoding := (Encoding.fin 4).sum (BinaryGamma.decoderEncoding.sum BinaryGamma.decoderEncoding)
def fieldsBound (L : Nat) := 28*L+59

def FieldsResult (result : Option (Code × Word)) (decision : Bool) (out : Store) : Prop :=
  match result with
  | none => decision=false
  | some (q,tail) => decision=true ∧ out=fields q tail

theorem readFields_runs (bits : Word) :
    ∃t decision out, t≤fieldsBound bits.length ∧
      Exec readFields readFields.start (initial bits) t (decision,out) ∧
      FieldsResult (rawParse bits) decision out := by
  cases bits with
  | nil =>
    exact ⟨2,false,initial [],by simp [fieldsBound],
      exec_seq_failure readSign _ readSign_nil,rfl⟩
  | cons b bs =>
    obtain ⟨t,decision,r,ht,he,hr⟩ := gamma_runs false bs (signStore b bs)
      (by simp [signStore,initial]) (by simp [signStore,initial])
      (by simp [signStore,initial,numberSlot])
      (by simp [signStore,initial]) (by simp [signStore,initial])
    cases hn : BinaryGamma.decode bs with
    | none =>
      have hh : decision=false := by simpa [GammaResult,hn] using hr
      subst decision
      refine ⟨3+t,false,r,?_,exec_seq readSign _ (readSign_cons b bs)
        (exec_seq_failure (gamma false) (gamma true) he),?_⟩
      · unfold fieldsBound BinaryGamma.decoderBound at *
        simp only [List.length_cons]
        omega
      · simp [FieldsResult,rawParse,hn]
    | some first =>
      rcases first with ⟨n,rest⟩
      have hh : decision=true ∧ r=gammaStore (signStore b bs) false n rest := by
        simpa [GammaResult,hn] using hr
      rcases hh with ⟨rfl,rfl⟩
      let mid := gammaStore (signStore b bs) false n rest
      obtain ⟨s,decision,out,hs,hsecond,hresult⟩ := gamma_runs true rest mid
        (by simp [mid,gammaStore,numberSlot]) (by simp [mid,gammaStore,numberSlot])
        (by simp [mid,gammaStore,numberSlot,signStore,initial])
        (by simp [mid,gammaStore,numberSlot,signStore,initial])
        (by simp [mid,gammaStore,numberSlot,signStore,initial])
      have hrest : rest.length≤bs.length := by
        have hh := (BinaryGamma.decode_some bs n rest hn).2.2
        omega
      have hall := exec_seq readSign _ (readSign_cons b bs)
        (exec_seq (gamma false) (gamma true) he hsecond)
      refine ⟨3+(t+s),decision,out,?_,hall,?_⟩
      · unfold fieldsBound BinaryGamma.decoderBound at *
        simp only [List.length_cons]
        omega
      · cases hd : BinaryGamma.decode rest with
        | none => simpa [FieldsResult,rawParse,hn,hd,GammaResult] using hresult
        | some second =>
          rcases second with ⟨d,tail⟩
          have hh : decision=true ∧ out=gammaStore mid true d tail := by
            simpa [GammaResult,hd] using hresult
          have heq := fields_of_gammas b bs n rest d tail
          simpa [FieldsResult,rawParse,hn,hd,mid,heq] using hh

end ConvexUnfolding.TargetRuntime.BinaryRational
