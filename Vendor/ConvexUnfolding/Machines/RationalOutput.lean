module

public import ConvexUnfolding.Machines.RationalPairOutput

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The actual tagged full-record output wrapper for the unchanged CUN rational
parser. Success returns sign, binary numerator, binary denominator-minus-one
and exact suffix. Failure clears the actual output and writes `[false]`.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryRational

open Complexity Complexity.StackProgram Complexity.StackWords BinaryArithmetic
open Complexity.StackMachine (set)

def rationalWord (bits : Word) : Word :=
  match parse bits with
  | none => [false]
  | some (q,tail) =>
      true::q.negative::pairWords q.numerator (pairWords q.denominatorMinusOne tail)

theorem rationalWord_length (bits : Word) : (rationalWord bits).length≤2*bits.length+4 := by
  cases hp : parse bits with
  | none => simp [rationalWord,hp]
  | some pair =>
    rcases pair with ⟨q,tail⟩
    have hl := (parse_some bits q tail hp).2.2.2.2
    simp only [rationalWord,hp,pairWords,List.length_cons,List.length_append,List.length_replicate]
    omega

namespace Output

/-- The saved one-bit sign is moved onto the completed pair frame, then
the success tag is emitted. Both operations are literal stack programs. -/
def finish := seq (transfer signReg source) (push source true)
def finishEncoding := (Encoding.fin 3).sum Encoding.bool

theorem finish_runs (r : Store) (negative : Bool) (payload : Word)
    (hs : r signReg=[negative]) (ho : r source=payload) :
    ∃out, Exec finish finish.start r 6 (true,out) ∧
      out source=true::negative::payload := by
  let mid := set (set r signReg []) source (negative::payload)
  have hmove := exec_transfer signReg source (by decide) r
  have hmove' : Exec (transfer signReg source) 0 r 4 (true,mid) := by
    simpa [mid,hs,ho] using hmove
  have hpush := exec_push source true mid
  refine ⟨set mid source (true::mid source),exec_seq _ _ hmove' hpush,?_⟩
  simp [mid]

def success := seq (packStage true) (seq (packStage false) finish)
def successEncoding := packStageEncoding.sum (packStageEncoding.sum finishEncoding)

/-- Serialize the preserved fields through two renamed calls to the
inherited pair-output program. Scratch sizes are bounded by the actual
execution-length theorem, so no successful-register cleanliness is assumed. -/
theorem success_runs (r : Store) (q : Code) (tail : Word) (B : Nat)
    (hB : ∀j,(r j).length≤B) (hfields : SameFields q tail r) :
    ∃t out, t≤399*B+552 ∧
      Exec success success.start r t (true,out) ∧
      out source=true::q.negative::pairWords q.numerator (pairWords q.denominatorMinusOne tail) := by
  obtain ⟨t,mid,ht,hinner,hinnerout,hinnerframe⟩ := packStage_runs true r B hB
  have hmidB := StackThreeSAT.exec_length_le _ packStageEncoding hinner B hB
  obtain ⟨s,packed,hs,houter,houterout,houterframe⟩ := packStage_runs false mid (B+t) hmidB
  have hsign : packed signReg=[q.negative] :=
    (houterframe signReg (packSlot_avoids_sign false)).trans
      ((hinnerframe signReg (packSlot_avoids_sign true)).trans hfields.2.1)
  have hn : mid numerator=q.numerator :=
    (hinnerframe numerator inner_avoids_numerator).trans hfields.2.2.1
  have hd : mid 4=pairWords q.denominatorMinusOne tail := by
    simpa [packSlot,hfields.1,hfields.2.2.2] using hinnerout
  have hout : packed source=pairWords q.numerator (pairWords q.denominatorMinusOne tail) := by
    simpa [packSlot,hn,hd] using houterout
  obtain ⟨out,hfinish,houtput⟩ := finish_runs packed q.negative _ hsign hout
  refine ⟨t+(s+6),out,by omega,exec_seq _ _ hinner (exec_seq _ _ houter hfinish),houtput⟩

def failure := seq (clear (k:=13) source) (push source false)
def failureEncoding := Encoding.bool.sum Encoding.bool

theorem failure_runs (r : Store) :
    Exec failure failure.start r ((r source).length+4) (true,set r source [false]) := by
  have hc := exec_clear source r
  have hp := exec_push source false (set r source [])
  have he := exec_seq _ _ hc hp
  change Exec failure (.inl false) r ((r source).length+4) (true,set r source [false])
  simpa [failure,Nat.add_assoc] using he

def program := StackThreeSAT.branchResult BinaryRational.program success failure
def programEncoding := BinaryRational.programEncoding.sum (successEncoding.sum failureEncoding)
def bound (L : Nat) := 400*(L+BinaryRational.bound L)+600

theorem initial_lengths (bits : Word) : ∀j,(initial bits j).length≤bits.length := by
  intro j
  by_cases hj : j=source <;> simp [initial,hj]

/-- All inputs, including malformed encodings and noncanonical fractions,
produce the exact tagged word within a proved polynomial stack budget. -/
theorem program_runs (bits : Word) :
    ∃t out, t≤bound bits.length ∧
      Exec program program.start (initial bits) t (true,out) ∧
      out source=rationalWord bits := by
  obtain ⟨t,decision,r,ht,he,hr⟩ := BinaryRational.program_runs bits
  have hlength := StackThreeSAT.exec_length_le _ BinaryRational.programEncoding he bits.length
    (initial_lengths bits)
  cases hp : parse bits with
  | none =>
    have hd : decision=false := by simpa [ParseResult,hp] using hr
    subst decision
    have hs := hlength source
    change (r source).length≤bits.length+t at hs
    refine ⟨t+((r source).length+4),set r source [false],?_,
      StackThreeSAT.exec_branchResult_false BinaryRational.program success failure he (failure_runs r),?_⟩
    · unfold bound
      omega
    · simp [rationalWord,hp]
  | some pair =>
    rcases pair with ⟨q,tail⟩
    have hh : decision=true ∧ SameFields q tail r := by simpa [ParseResult,hp] using hr
    rcases hh with ⟨rfl,hfields⟩
    obtain ⟨s,out,hs,houtput,hword⟩ := success_runs r q tail (bits.length+t) hlength hfields
    refine ⟨t+s,out,?_,
      StackThreeSAT.exec_branchResult_true BinaryRational.program success failure he houtput,?_⟩
    · unfold bound
      omega
    · simpa [rationalWord,hp] using hword

end Output
end ConvexUnfolding.TargetRuntime.BinaryRational
