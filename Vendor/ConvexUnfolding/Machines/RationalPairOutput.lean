module

public import ConvexUnfolding.Machines.RegisteredRationalParser
public import ConvexUnfolding.Machines.Arithmetic.BinaryPairOutput

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Counted reuse of the existing binary pair-output program in the rational
parser's fourteen registers. The inner frame preserves the numerator and
sign; the outer frame preserves the sign. Every scratch clear is executed
and charged, including scratch left by canonicality checking.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryRational.Output

open Complexity Complexity.StackProgram Complexity.StackWords BinaryArithmetic
open Complexity.StackMachine (set)
open ConvexUnfolding.CNSVerifier (pull liftProgram lift_exec Frame)

/-- Inner: `(denominatorMinusOne, suffix)` into register 4.
Outer: `(numerator, innerFrame)` into the physical output register 0. -/
def packSlot (inner : Bool) (i : Fin 7) : Fin 14 :=
  if i=0 then (if inner then 4 else 0)
  else if i=1 then 7
  else if i=2 then (if inner then 0 else 4)
  else if i=3 then (if inner then 3 else 2)
  else if i=4 then 5
  else if i=5 then 8
  else 6

theorem packSlot_injective (inner : Bool) : Function.Injective (packSlot inner) := by
  change ∀i j : Fin 7, packSlot inner i=packSlot inner j → i=j
  cases inner <;> decide +kernel

theorem packSlot_avoids_sign (inner : Bool) : ∀i,packSlot inner i≠signReg := by
  cases inner <;> decide +kernel

theorem inner_avoids_numerator : ∀i,packSlot true i≠numerator := by decide +kernel

def prepare (inner : Bool) := seq (clear (packSlot inner 0))
  (seq (clear (packSlot inner 4)) (clear (packSlot inner 6)))
def prepareEncoding := Encoding.bool.sum (Encoding.bool.sum Encoding.bool)
def prepared (inner : Bool) (r : Store) : Store :=
  set (set (set r (packSlot inner 0) []) (packSlot inner 4) []) (packSlot inner 6) []
def prepareTime (inner : Bool) (r : Store) :=
  (r (packSlot inner 0)).length+(r (packSlot inner 4)).length+
    (r (packSlot inner 6)).length+6

theorem prepare_runs (inner : Bool) (r : Store) :
    Exec (prepare inner) (prepare inner).start r (prepareTime inner r) (true,prepared inner r) := by
  have h0 := exec_clear (packSlot inner 0) r
  have h4 := exec_clear (packSlot inner 4) (set r (packSlot inner 0) [])
  have h6 := exec_clear (packSlot inner 6)
    (set (set r (packSlot inner 0) []) (packSlot inner 4) [])
  have he := exec_seq _ _ h0 (exec_seq _ _ h4 h6)
  have ht : (r (packSlot inner 0)).length+2+
      (((set r (packSlot inner 0) []) (packSlot inner 4)).length+2+
        (((set (set r (packSlot inner 0) []) (packSlot inner 4) []) (packSlot inner 6)).length+2))=
      prepareTime inner r := by
    cases inner <;> simp [prepareTime,packSlot] <;> omega
  rw [ht] at he
  exact he

theorem prepared_frame (inner : Bool) (r : Store) : Frame (packSlot inner) r (prepared inner r) :=
  (CNSVerifier.frame_set (packSlot inner) r 0 []).trans
    ((CNSVerifier.frame_set (packSlot inner) (set r (packSlot inner 0) []) 4 []).trans
      (CNSVerifier.frame_set (packSlot inner)
        (set (set r (packSlot inner 0) []) (packSlot inner 4) []) 6 []))

theorem prepared_clean (inner : Bool) (r : Store) :
    Division.Clean (pull (packSlot inner) (prepared inner r)) := by
  cases inner <;> simp [Division.Clean,pull,prepared,packSlot]

theorem prepared_quotient (inner : Bool) (r : Store) :
    (pull (packSlot inner) (prepared inner r)) Division.quotientReg=r (packSlot inner 3) := by
  cases inner <;> simp [pull,prepared,packSlot]

theorem prepared_remainder (inner : Bool) (r : Store) :
    (pull (packSlot inner) (prepared inner r)) Division.remainderReg=r (packSlot inner 2) := by
  cases inner <;> simp [pull,prepared,packSlot]

def packStage (inner : Bool) := seq (prepare inner) (liftProgram (packSlot inner) Division.pack)
def packStageEncoding := prepareEncoding.sum Division.packEncoding

/-- A literal pair-output call with actual scratch cleanup and an exact
outside-register frame. The uniform cost is linear in the register cap. -/
theorem packStage_runs (inner : Bool) (r : Store) (B : Nat)
    (hB : ∀j,(r j).length≤B) :
    ∃t out, t≤19*B+26 ∧
      Exec (packStage inner) (packStage inner).start r t (true,out) ∧
      out (packSlot inner 0)=pairWords (r (packSlot inner 3)) (r (packSlot inner 2)) ∧
      Frame (packSlot inner) r out := by
  obtain ⟨low,hpack,hout⟩ := Division.pack_runs
    (pull (packSlot inner) (prepared inner r)) (prepared_clean inner r)
  rw [prepared_quotient,prepared_remainder] at hpack hout
  obtain ⟨out,hexec,hpull,hframe⟩ := lift_exec (packSlot inner)
    (packSlot_injective inner) hpack (prepared inner r) rfl
  have houtput : out (packSlot inner 0)=
      pairWords (r (packSlot inner 3)) (r (packSlot inner 2)) := by
    exact (congrFun hpull Division.sourceReg).trans hout
  refine ⟨prepareTime inner r+
      (11*(r (packSlot inner 3)).length+5*(r (packSlot inner 2)).length+20),out,?_,
    exec_seq _ _ (prepare_runs inner r) hexec,houtput,(prepared_frame inner r).trans hframe⟩
  have h0 := hB (packSlot inner 0)
  have h4 := hB (packSlot inner 4)
  have h6 := hB (packSlot inner 6)
  have h3 := hB (packSlot inner 3)
  have h2 := hB (packSlot inner 2)
  unfold prepareTime
  omega

end ConvexUnfolding.TargetRuntime.BinaryRational.Output
