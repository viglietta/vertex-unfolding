module

public import ConvexUnfolding.Machines.BinaryGammaDecoder
public import ConvexUnfolding.Machines.Arithmetic.BinaryPairOutput
public import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryAdd

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Actual single-output framing for the binary gamma parser. Success writes
`true :: pairWords decoded suffix`; failure writes `[false]`. Register
movement and all output bits are included in the all-word linear clock.
-/

@[expose] public section
namespace ConvexUnfolding.TargetRuntime.BinaryGamma

open Complexity Complexity.StackProgram Complexity.StackWords BinaryArithmetic
open Complexity.StackMachine (set)

def moveResult := seq (transfer number (5:Fin 7))
  (seq (transfer (5:Fin 7) one)
    (seq (transfer source (5:Fin 7)) (transfer (5:Fin 7) number)))
def moveResultEncoding := (Encoding.fin 3).sum
  ((Encoding.fin 3).sum ((Encoding.fin 3).sum (Encoding.fin 3)))
def success := seq moveResult (seq Division.pack (push source true))
def successEncoding := moveResultEncoding.sum (Division.packEncoding.sum Encoding.bool)
def failure := seq (clear (k:=6) source) (push source false)
def failureEncoding := Encoding.bool.sum Encoding.bool

theorem success_runs (r : Store) (v tail : Word) (hs : r source=tail) (hn : r number=v)
    (h1 : r one=[]) (hw : r work=[]) (h5 : r 5=[]) (h6 : r 6=[]) :
    ∃out, Exec success success.start r (15*v.length+9*tail.length+30) (true,out) ∧
      out source=true::pairWords v tail := by
  let r₁ := set (set r number []) (5:Fin 7) v.reverse
  let r₂ := set (set r₁ (5:Fin 7) []) one v
  let r₃ := set (set r₂ source []) (5:Fin 7) tail.reverse
  let r₄ := set (set r₃ (5:Fin 7) []) number tail
  have hfirst := exec_transfer number (5:Fin 7) (by decide) r
  have hfirst' : Exec (transfer number (5:Fin 7)) 0 r (2*v.length+2) (true,r₁) := by
    simpa [r₁,hn,h5] using hfirst
  have hsecond := exec_transfer (5:Fin 7) one (by decide) r₁
  have hsecond' : Exec (transfer (5:Fin 7) one) 0 r₁ (2*v.length+2) (true,r₂) := by
    simpa [r₂,r₁,h1] using hsecond
  have hthird := exec_transfer source (5:Fin 7) (by decide) r₂
  have hthird' : Exec (transfer source (5:Fin 7)) 0 r₂ (2*tail.length+2) (true,r₃) := by
    simpa [r₃,r₂,r₁,hs] using hthird
  have hfourth := exec_transfer (5:Fin 7) number (by decide) r₃
  have hfourth' : Exec (transfer (5:Fin 7) number) 0 r₃ (2*tail.length+2) (true,r₄) := by
    simpa [r₄,r₃,r₂,r₁] using hfourth
  have hclean : Division.Clean r₄ := by simp [Division.Clean,r₄,r₃,r₂,r₁,hw,h6]
  obtain ⟨out,hpack,hout⟩ := Division.pack_runs r₄ hclean
  have hpack' : Exec Division.pack Division.pack.start r₄
      (11*v.length+5*tail.length+20) (true,out) := by
    simpa [r₄,r₃,r₂,r₁] using hpack
  have hout' : out source=pairWords v tail := by
    simpa [r₄,r₃,r₂,r₁] using hout
  let final := set out source (true::pairWords v tail)
  have hpush := exec_push source true out
  have hpush' : Exec (push source true) false out 2 (true,final) := by
    simpa [final,hout'] using hpush
  have hmove := exec_seq _ _ hfirst' (exec_seq _ _ hsecond' (exec_seq _ _ hthird' hfourth'))
  have hall := exec_seq moveResult _ hmove (exec_seq Division.pack _ hpack' hpush')
  refine ⟨final,?_,by simp [final]⟩
  have ht : 15*v.length+9*tail.length+30=
      2*v.length+2+(2*v.length+2+(2*tail.length+2+(2*tail.length+2)))+
        (11*v.length+5*tail.length+20+2) := by omega
  rw [ht]
  exact hall

theorem failure_runs (r : Store) :
    Exec failure failure.start r ((r source).length+4) (true,set r source [false]) := by
  have hc := exec_clear source r
  have hp := exec_push source false (set r source [])
  have he := exec_seq _ _ hc hp
  change Exec failure (.inl false) r ((r source).length+4) (true,set r source [false])
  simpa [failure,Nat.add_assoc] using he

def program := StackThreeSAT.branchResult decoder success failure
def programEncoding := decoderEncoding.sum (successEncoding.sum failureEncoding)
def bound (L : Nat) := 29*L+60
def wordFunction (bits : Word) : Word :=
  match decode bits with
  | none => [false]
  | some (v,tail) => true::pairWords v tail

theorem program_runs (bits : Word) :
    ∃t out, t≤bound bits.length ∧
      Exec program program.start (StackPair.initial bits) t (true,out) ∧
      out source=wordFunction bits := by
  obtain ⟨t,decision,r,ht,he,hr⟩ := decoder_runs bits (StackPair.initial bits)
    (by simp [StackPair.initial,StackPair.input])
    (by simp [StackPair.initial,StackPair.input])
    (by simp [StackPair.initial,StackPair.input])
    (by simp [StackPair.initial,StackPair.input])
    (by simp [StackPair.initial,StackPair.input])
  cases hp : decode bits with
  | none =>
    have hd : decision=false := by simpa [RawResult,hp] using hr
    subst decision
    have hlength := StackThreeSAT.exec_length_le _ decoderEncoding he bits.length
      (initial_lengths bits) source
    change (r source).length≤bits.length+t at hlength
    refine ⟨t+((r source).length+4),set r source [false],?_,
      StackThreeSAT.exec_branchResult_false decoder success failure he (failure_runs r),?_⟩
    · unfold bound decoderBound at *
      omega
    · simp [wordFunction,hp]
  | some pair =>
    rcases pair with ⟨v,tail⟩
    have hh : decision=true ∧ r=rawStore (StackPair.initial bits) v tail := by
      simpa [RawResult,hp] using hr
    rcases hh with ⟨rfl,rfl⟩
    obtain ⟨out,hformat,hout⟩ := success_runs (rawStore (StackPair.initial bits) v tail) v tail
      (by simp [rawStore]) (by simp [rawStore])
      (by simp [rawStore,StackPair.initial,StackPair.input])
      (by simp [rawStore,StackPair.initial,StackPair.input])
      (by simp [rawStore,StackPair.initial,StackPair.input])
      (by simp [rawStore,StackPair.initial,StackPair.input])
    have hlen := (decode_some bits v tail hp).2.2
    refine ⟨t+(15*v.length+9*tail.length+30),out,?_,
      StackThreeSAT.exec_branchResult_true decoder success failure he hformat,?_⟩
    · unfold bound decoderBound at *
      omega
    · simpa [wordFunction,hp] using hout

end ConvexUnfolding.TargetRuntime.BinaryGamma
