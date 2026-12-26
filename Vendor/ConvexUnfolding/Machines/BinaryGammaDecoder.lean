module

public import ConvexUnfolding.Machines.BinaryGammaFinish

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Total unbounded-value binary gamma decoding for the actual CUN parser.
The graph has an all-word linear stack clock and exact suffix, canonical
binary result and failure semantics; no unary expansion of a value occurs.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryGamma

open Complexity Complexity.StackProgram BinaryArithmetic

def decoder := StackThreeSAT.branchResult raw decrementProgram (stop 6 false)
def decoderEncoding := (Encoding.fin 8).sum (decrementProgramEncoding.sum Encoding.unit)
def decoderBound (L : Nat) := 14*L+28

/-- Every input word has a counted execution of the actual decoder.
Only the parser's scratch registers must start empty; all other registers
are preserved on success by the exact `RawResult` store equation. -/
theorem decoder_runs (bits : Word) (r : Store) (hs : r source=bits)
    (hc : r counter=[]) (hn : r number=[]) (h1 : r one=[]) (hw : r work=[]) :
    ∃t decision out, t≤decoderBound bits.length ∧
      Exec decoder decoder.start r t (decision,out) ∧ RawResult r (decode bits) decision out := by
  obtain ⟨t,decision,m,ht,he,hr⟩ := scan_runs 0 bits r hs (by simpa using hc) hn
  cases hp : scanBinary 0 bits with
  | none =>
    have hd : decision=false := by simpa [RawResult,hp] using hr
    subst decision
    refine ⟨t+1,false,m,by unfold decoderBound; omega,
      StackThreeSAT.exec_branchResult_false raw decrementProgram (stop 6 false)
        he (exec_stop 6 false m),?_⟩
    simp [RawResult,decode,hp]
  | some pair =>
    rcases pair with ⟨v,tail⟩
    have hh : decision=true ∧ m=rawStore r v tail := by simpa [RawResult,hp] using hr
    rcases hh with ⟨rfl,rfl⟩
    obtain ⟨s,hst,hdec⟩ := decrement_runs (rawStore r v tail)
      (by simp [rawStore,h1]) (by simp [rawStore,hw])
    have hv : v.length≤bits.length := by
      have hh := scanBinary_lengths 0 bits v tail hp
      omega
    have hst' : s≤11*v.length+24 := by simpa [rawStore] using hst
    refine ⟨t+s,true,StackMachine.set (rawStore r v tail) number (decrement v),
      by unfold decoderBound; omega,?_,?_⟩
    · have hdec' : Exec decrementProgram decrementProgram.start (rawStore r v tail) s
          (true,StackMachine.set (rawStore r v tail) number (decrement v)) := by
        simpa [rawStore] using hdec
      exact StackThreeSAT.exec_branchResult_true raw decrementProgram (stop 6 false) he hdec'
    · simp [RawResult,decode,hp,rawStore]

theorem decoder_success (bits v tail : Word) (r : Store) (hs : r source=bits)
    (hc : r counter=[]) (hn : r number=[]) (h1 : r one=[]) (hw : r work=[])
    (h : decode bits=some (v,tail)) :
    ∃t, t≤decoderBound bits.length ∧ Exec decoder decoder.start r t (true,rawStore r v tail) ∧
      BinaryTarget.parseNat bits=some (value v,tail) ∧ Canonical v ∧
      v.length+tail.length≤bits.length := by
  obtain ⟨t,decision,out,ht,he,hr⟩ := decoder_runs bits r hs hc hn h1 hw
  have hh : decision=true ∧ out=rawStore r v tail := by simpa [RawResult,h] using hr
  rcases hh with ⟨rfl,rfl⟩
  have hsem := decode_some bits v tail h
  exact ⟨t,ht,he,hsem⟩

theorem decoder_rejects (bits : Word) (r : Store) (hs : r source=bits)
    (hc : r counter=[]) (hn : r number=[]) (h1 : r one=[]) (hw : r work=[])
    (h : BinaryTarget.parseNat bits=none) :
    ∃t out, t≤decoderBound bits.length ∧ Exec decoder decoder.start r t (false,out) := by
  obtain ⟨t,decision,out,ht,he,hr⟩ := decoder_runs bits r hs hc hn h1 hw
  have hd := (decode_none_iff bits).mpr h
  have hh : decision=false := by simpa [RawResult,hd] using hr
  subst decision
  exact ⟨t,out,ht,he⟩

end ConvexUnfolding.TargetRuntime.BinaryGamma
