module

public import ConvexUnfolding.Machines.BinaryRationalWords
public import ConvexUnfolding.Machines.BinaryGammaDecoder

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Fourteen concrete rational-parser registers and exact-time embedding of
the proved binary gamma decoder. Source, sign and previously decoded fields
are preserved by the generic proved register-frame theorem.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryRational

open Complexity Complexity.StackProgram Complexity.StackWords BinaryArithmetic
open Complexity.StackMachine (set)
open ConvexUnfolding.CNSVerifier (pull liftProgram lift_exec Frame)

abbrev Store := StackMachine.Registers 13
abbrev source : Fin 14 := 0
abbrev signReg : Fin 14 := 1
abbrev numerator : Fin 14 := 2
abbrev denominatorMinusOne : Fin 14 := 3
abbrev denominator : Fin 14 := 4
abbrev temp : Fin 14 := 5
abbrev count : Fin 14 := 6
attribute [simp] source signReg numerator denominatorMinusOne denominator temp count

def initial (bits : Word) : Store := fun j => if j=source then bits else []
def fields (q : Code) (tail : Word) : Store :=
  set (set (set (initial tail) signReg [q.negative]) numerator q.numerator)
    denominatorMinusOne q.denominatorMinusOne

theorem pull_frame_eq {a b : Nat} (embedding : Fin (a+1) → Fin (b+1))
    (r s t : StackMachine.Registers b) (hp : pull embedding s=pull embedding t)
    (hs : Frame embedding r s) (ht : Frame embedding r t) : s=t := by
  funext j
  by_cases hj : ∃i,embedding i=j
  · obtain ⟨i,rfl⟩ := hj
    exact congrFun hp i
  · have hne : ∀i,embedding i≠j := by intro i hi; exact hj ⟨i,hi⟩
    exact (hs j hne).trans (ht j hne).symm

def numberSlot (second : Bool) : Fin 14 := if second then denominatorMinusOne else numerator
def gammaEmbedding (second : Bool) (i : Fin 7) : Fin 14 :=
  if i=0 then source else if i=1 then count else if i=2 then numberSlot second
  else if i=3 then 7 else if i=4 then 8 else if i=5 then 9 else 10

theorem gammaEmbedding_injective (second : Bool) : Function.Injective (gammaEmbedding second) := by
  change ∀i j : Fin 7, gammaEmbedding second i=gammaEmbedding second j → i=j
  cases second <;> decide +kernel

def gamma (second : Bool) := liftProgram (gammaEmbedding second) BinaryGamma.decoder
def gammaStore (r : Store) (second : Bool) (v tail : Word) : Store :=
  set (set (set r source tail) count []) (numberSlot second) v

def GammaResult (r : Store) (second : Bool) (result : Option (Word × Word))
    (decision : Bool) (out : Store) : Prop :=
  match result with
  | none => decision=false
  | some (v,tail) => decision=true ∧ out=gammaStore r second v tail

theorem pull_gammaStore (r : Store) (second : Bool) (v tail : Word) :
    pull (gammaEmbedding second) (gammaStore r second v tail)=
      BinaryGamma.rawStore (pull (gammaEmbedding second) r) v tail := by
  change pull (gammaEmbedding second)
    (set (set (set r (gammaEmbedding second 0) tail) (gammaEmbedding second 1) [])
      (gammaEmbedding second 2) v) = _
  rw [CNSVerifier.pull_set _ (gammaEmbedding_injective second),
    CNSVerifier.pull_set _ (gammaEmbedding_injective second),
    CNSVerifier.pull_set _ (gammaEmbedding_injective second)]
  rfl

theorem frame_gammaStore (r : Store) (second : Bool) (v tail : Word) :
    Frame (gammaEmbedding second) r (gammaStore r second v tail) := by
  exact (CNSVerifier.frame_set (gammaEmbedding second) r 0 tail).trans
    ((CNSVerifier.frame_set (gammaEmbedding second) (set r source tail) 1 []).trans
      (CNSVerifier.frame_set (gammaEmbedding second) (set (set r source tail) count []) 2 v))

theorem gamma_runs (second : Bool) (bits : Word) (r : Store)
    (hs : r source=bits) (hc : r count=[]) (hn : r (numberSlot second)=[])
    (h7 : r 7=[]) (h8 : r 8=[]) :
    ∃t decision out, t≤BinaryGamma.decoderBound bits.length ∧
      Exec (gamma second) (gamma second).start r t (decision,out) ∧
      GammaResult r second (BinaryGamma.decode bits) decision out := by
  obtain ⟨t,decision,low,ht,he,hresult⟩ := BinaryGamma.decoder_runs bits
    (pull (gammaEmbedding second) r) hs hc hn h7 h8
  obtain ⟨out,hout,hpull,hframe⟩ := lift_exec (gammaEmbedding second)
    (gammaEmbedding_injective second) he r rfl
  refine ⟨t,decision,out,ht,hout,?_⟩
  cases hd : BinaryGamma.decode bits with
  | none => simpa [GammaResult,BinaryGamma.RawResult,hd] using hresult
  | some pair =>
    rcases pair with ⟨v,tail⟩
    have hh : decision=true ∧ low=BinaryGamma.rawStore (pull (gammaEmbedding second) r) v tail := by
      simpa [BinaryGamma.RawResult,hd] using hresult
    refine ⟨hh.1,?_⟩
    apply pull_frame_eq (gammaEmbedding second) r out (gammaStore r second v tail)
    · exact hpull.trans (hh.2.trans (pull_gammaStore r second v tail).symm)
    · exact hframe
    · exact frame_gammaStore r second v tail

end ConvexUnfolding.TargetRuntime.BinaryRational
