module

public import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryQuotient
public import ConvexUnfolding.Machines.RationalRegisters
public import Complexity.Composition

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Registered pairing closure for positive-factor recovery. On paired input
`(instance, answer)`, a supplied registered factor transducer is actually
simulated with the answer in a disjoint register, then the inherited pair
serializer writes `(answer, factor instance)`. The all-input polynomial
proof includes decoding failures, tape normalization and scratch cleanup.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic.FactorPair

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set)
open ConvexUnfolding.CNSVerifier (pull liftProgram lift_exec Frame)

/-- The normalized three-register tape simulator avoids the answer slot. -/
def simulatorSlot (i : Fin 3) : Fin 7 := if i=0 then 0 else if i=1 then 2 else 4

theorem simulatorSlot_injective : Function.Injective simulatorSlot := by
  change ∀i j : Fin 3, simulatorSlot i=simulatorSlot j → i=j
  decide +kernel

theorem pull_unpacked (a b : Word) :
    pull simulatorSlot (StackPair.unpacked a b)=TapeToStacks.regs a [] [] := by
  funext i
  have hi : i=0 ∨ i=1 ∨ i=2 := (by decide +kernel : ∀j : Fin 3, j=0 ∨ j=1 ∨ j=2) i
  rcases hi with rfl | rfl | rfl <;>
    simp [pull,simulatorSlot,StackPair.unpacked,StackPair.input,StackPair.certificate,TapeToStacks.regs]

theorem unpacked_set (a b c : Word) :
    set (StackPair.unpacked a b) (0:Fin 7) c=StackPair.unpacked c b := by
  funext j
  by_cases hj : j=0 <;> simp [StackMachine.set,StackPair.unpacked,StackPair.input,hj]

theorem simulate_runs (M : Machine) (fuel : Nat) (a b : Word) (tape : Tape)
    (h : runInput M fuel a=some (true,tape)) :
    ∃t, t≤18*(a.length+fuel+2) ∧
      Exec (liftProgram simulatorSlot (TapeToStacks.normalized M))
        (TapeToStacks.normalized M).start (StackPair.unpacked a b) t
        (true,StackPair.unpacked tape.output b) := by
  obtain ⟨t,ht,he⟩ := TapeToStacks.exec_normalized M fuel a tape h
  obtain ⟨out,hout,hpull,hframe⟩ := lift_exec simulatorSlot simulatorSlot_injective he
    (StackPair.unpacked a b) (pull_unpacked a b)
  have htarget : Frame simulatorSlot (StackPair.unpacked a b) (StackPair.unpacked tape.output b) := by
    rw [←unpacked_set a b tape.output]
    exact CNSVerifier.frame_set simulatorSlot _ 0 _
  have heq : out=StackPair.unpacked tape.output b :=
    BinaryRational.pull_frame_eq simulatorSlot _ out _
      (hpull.trans (pull_unpacked tape.output b).symm) hframe htarget
  subst out
  exact ⟨t,ht,hout⟩

/-- Reuse pair output with the saved answer as the first field. -/
def packSlot (i : Fin 7) : Fin 7 :=
  if i=0 then 0 else if i=1 then 3 else if i=2 then 2
  else if i=3 then 1 else if i=4 then 4 else if i=5 then 5 else 6

theorem packSlot_injective : Function.Injective packSlot := by
  change ∀i j : Fin 7, packSlot i=packSlot j → i=j
  decide +kernel

def finish := seq (copy (0:Fin 7) 2 4)
  (seq (clear (0:Fin 7)) (liftProgram packSlot Division.pack))
def finishEncoding := copyMapEncoding.sum (Encoding.bool.sum Division.packEncoding)

theorem finish_runs (factor answer : Word) :
    ∃out, Exec finish finish.start (StackPair.unpacked factor answer)
      (11*factor.length+11*answer.length+28) (true,out) ∧
      out 0=pairWords answer factor := by
  let r := StackPair.unpacked factor answer
  let mid := set r (2:Fin 7) factor
  let ready := set mid (0:Fin 7) []
  have hc := exec_copy (0:Fin 7) 2 4 (by decide) (by decide) (by decide) r
    (by simp [r,StackPair.unpacked,StackPair.input,StackPair.certificate])
  have hc' : Exec (copy (0:Fin 7) 2 4) (.inl false) r (5*factor.length+6) (true,mid) := by
    simpa [r,mid,StackPair.unpacked,StackPair.input,StackPair.certificate] using hc
  have hclear := exec_clear (0:Fin 7) mid
  have hclear' : Exec (clear (0:Fin 7)) false mid (factor.length+2) (true,ready) := by
    simpa [mid,ready,r,StackPair.unpacked,StackPair.input,StackPair.certificate] using hclear
  have hclean : Division.Clean (pull packSlot ready) := by
    simp [Division.Clean,pull,packSlot,ready,mid,r,StackPair.unpacked,StackPair.input,StackPair.certificate]
  obtain ⟨low,hpack,houtput⟩ := Division.pack_runs (pull packSlot ready) hclean
  have hpack' : Exec Division.pack Division.pack.start (pull packSlot ready)
      (11*answer.length+5*factor.length+20) (true,low) := by
    simpa [pull,packSlot,ready,mid,r,StackPair.unpacked,StackPair.input,StackPair.certificate] using hpack
  have houtput' : low 0=pairWords answer factor := by
    simpa [pull,packSlot,ready,mid,r,StackPair.unpacked,StackPair.input,StackPair.certificate] using houtput
  obtain ⟨out,hout,hpull,_⟩ := lift_exec packSlot packSlot_injective hpack' ready rfl
  have hall := exec_seq _ _ hc' (exec_seq _ _ hclear' hout)
  have ht : 5*factor.length+6+(factor.length+2+(11*answer.length+5*factor.length+20))=
      11*factor.length+11*answer.length+28 := by omega
  rw [ht] at hall
  exact ⟨out,hall,(congrFun hpull 0).trans houtput'⟩

def program (M : Machine) := seq (liftProgram simulatorSlot (TapeToStacks.normalized M)) finish
def encoding (M : Machine) := (TapeToStacks.normalEncoding M).sum finishEncoding
def bound (c k L : Nat) := 40*(L+powerBound c k L)+64

theorem bound_polynomial (c k : Nat) : PolynomialBound (bound c k) :=
  ((PolynomialBound.constant 40).mul
    (PolynomialBound.identity.add (PolynomialBound.power c k))).add (PolynomialBound.constant 64)

theorem program_runs (M : Machine) (c k : Nat) (f : Word → Word)
    (hM : ∀a, ∃t tape, t≤powerBound c k a.length ∧
      runInput M t a=some (true,tape) ∧ tape.output=f a)
    (L : Nat) (a b : Word) (hlen : a.length+b.length≤L) :
    ∃t out, t≤bound c k L ∧
      Exec (program M) (program M).start (StackPair.unpacked a b) t (true,out) ∧
      out 0=pairWords b (f a) := by
  obtain ⟨fuel,tape,hfuel,hphysical,houtput⟩ := hM a
  obtain ⟨t,ht,hsim⟩ := simulate_runs M fuel a b tape hphysical
  obtain ⟨out,hfinish,hout⟩ := finish_runs tape.output b
  have hsize := runInput_output_length_le M fuel a (true,tape) hphysical
  change tape.output.length≤a.length+2*fuel at hsize
  have hbound := Nat.le_trans hfuel (powerBound_mono c k (show a.length≤L by omega))
  refine ⟨t+(11*tape.output.length+11*b.length+28),out,?_,exec_seq _ _ hsim hfinish,?_⟩
  · unfold bound
    omega
  · simpa [houtput] using hout

/-- Total word function: malformed outer pairs have the fixed empty output. -/
def wordFunction (f : Word → Word) := PairArithmetic.wordFunction (fun a b => pairWords b (f a))

@[simp] theorem wordFunction_pair (f : Word → Word) (a b : Word) :
    wordFunction f (pairWords a b)=pairWords b (f a) := by simp [wordFunction]

theorem wordFunction_polyTime (f : Word → Word) (hf : PolyTime f) : PolyTime (wordFunction f) := by
  obtain ⟨M,c,k,hM⟩ := hf
  exact PairArithmetic.wordFunction_polyTime (program M) (encoding M) (fun a b => pairWords b (f a))
    (bound c k) (bound_polynomial c k) (program_runs M c k f hM)

end ConvexUnfolding.TargetRuntime.BinaryArithmetic.FactorPair
