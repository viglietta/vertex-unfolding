module

public import ConvexUnfolding.Machines.RegisteredBooleanWords

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Registered concatenation, gating, word-level selection and constant words.
Concatenation is four counted stack transfers. A gate peeks at one control
bit and then either copies its data field or clears the output register.
Selection between two computed words is the concatenation of two opposite
gates, so both branches are computed and charged; no controller instruction
evaluates an unbounded predicate.
-/

@[expose] public section
namespace ConvexUnfolding.SectionF.RegisteredSelection

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set)
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps (pairWith pairWith_polyTime)

/-- Concatenate both fields of a pair; malformed framing gives the empty word. -/
def appendWord : Word → Word := PairArithmetic.wordFunction (fun a b => a++b)

@[simp] theorem appendWord_pair (a b : Word) : appendWord (pairWords a b)=a++b := by
  simp [appendWord]

def appendProgram :=
  seq (transfer (0:Fin 7) 2) (seq (transfer (1:Fin 7) 4)
    (seq (transfer (4:Fin 7) 0) (transfer (2:Fin 7) 0)))
def appendEncoding :=
  (Encoding.fin 3).sum ((Encoding.fin 3).sum ((Encoding.fin 3).sum (Encoding.fin 3)))
def appendBound (L : Nat) := 4*L+8

theorem appendProgram_runs (L : Nat) (a b : Word) (hlen : a.length+b.length≤L) :
    ∃t out, t≤appendBound L ∧
      Exec appendProgram appendProgram.start (StackPair.unpacked a b) t (true,out) ∧
      out 0=a++b := by
  let r := StackPair.unpacked a b
  let r1 := set (set r (0:Fin 7) []) (2:Fin 7) ((r 0).reverse++r 2)
  let r2 := set (set r1 (1:Fin 7) []) (4:Fin 7) ((r1 1).reverse++r1 4)
  let r3 := set (set r2 (4:Fin 7) []) (0:Fin 7) ((r2 4).reverse++r2 0)
  let r4 := set (set r3 (2:Fin 7) []) (0:Fin 7) ((r3 2).reverse++r3 0)
  have h1 : Exec (transfer (0:Fin 7) 2) 0 r (2*(r 0).length+2) (true,r1) :=
    exec_transfer (0:Fin 7) 2 (by decide) r
  have h2 : Exec (transfer (1:Fin 7) 4) 0 r1 (2*(r1 1).length+2) (true,r2) :=
    exec_transfer (1:Fin 7) 4 (by decide) r1
  have h3 : Exec (transfer (4:Fin 7) 0) 0 r2 (2*(r2 4).length+2) (true,r3) :=
    exec_transfer (4:Fin 7) 0 (by decide) r2
  have h4 : Exec (transfer (2:Fin 7) 0) 0 r3 (2*(r3 2).length+2) (true,r4) :=
    exec_transfer (2:Fin 7) 0 (by decide) r3
  have hall := exec_seq _ _ h1 (exec_seq _ _ h2 (exec_seq _ _ h3 h4))
  have e0 : r 0=a := by simp [r,StackPair.unpacked,StackPair.input]
  have e1 : r1 1=b := by
    simp [r1,r,StackMachine.set,StackPair.unpacked,StackPair.input,StackPair.certificate]
  have e2 : r2 4=b.reverse := by
    simp [r2,r1,r,StackMachine.set,StackPair.unpacked,StackPair.input,StackPair.certificate]
  have e3 : r3 2=a.reverse := by
    simp [r3,r2,r1,r,StackMachine.set,StackPair.unpacked,StackPair.input,StackPair.certificate]
  have e4 : r4 0=a++b := by
    simp [r4,r3,r2,r1,r,StackMachine.set,StackPair.unpacked,StackPair.input,StackPair.certificate]
  refine ⟨_,r4,?_,hall,e4⟩
  rw [e0,e1,e2,e3]
  simp only [List.length_reverse]
  unfold appendBound
  omega

theorem appendWord_polyTime : PolyTime appendWord :=
  PairArithmetic.wordFunction_polyTime appendProgram appendEncoding (fun a b => a++b) appendBound
    (((PolynomialBound.constant 4).mul PolynomialBound.identity).add (PolynomialBound.constant 8))
    appendProgram_runs

/-- Pass the data field when a fixed truth table accepts the first control
bit, and emit the empty word otherwise. An absent control bit is false. -/
def gateWord (truth : Bool → Bool) : Word → Word :=
  PairArithmetic.wordFunction (fun a b => if truth (a.headD false) then b else [])

@[simp] theorem gateWord_pair (truth : Bool → Bool) (a b : Word) :
    gateWord truth (pairWords a b)=if truth (a.headD false) then b else [] := by
  simp [gateWord]

def gateProgram (truth : Bool → Bool) :=
  StackThreeSAT.branchResult (RegisteredBooleanWords.test (fun x _ => truth x))
    RegisteredPairMaps.secondProgram (clear (0:Fin 7))
def gateEncoding :=
  (Encoding.fin 4).sum (RegisteredPairMaps.secondEncoding.sum Encoding.bool)
def gateBound (L : Nat) := 5*L+11

theorem gateProgram_runs (truth : Bool → Bool) (L : Nat) (a b : Word)
    (hlen : a.length+b.length≤L) :
    ∃t out, t≤gateBound L ∧
      Exec (gateProgram truth) (gateProgram truth).start (StackPair.unpacked a b) t (true,out) ∧
      out 0=if truth (a.headD false) then b else [] := by
  have ht := RegisteredBooleanWords.test_runs (fun x _ => truth x) a b
  cases hv : truth (a.headD false) with
  | true =>
    have ht' : Exec (RegisteredBooleanWords.test (fun x _ => truth x))
        (RegisteredBooleanWords.test (fun x _ => truth x)).start (StackPair.unpacked a b) 3
        (true,StackPair.unpacked a b) := by simpa only [hv] using ht
    obtain ⟨s,out,hs,he,ho⟩ := RegisteredPairMaps.secondProgram_runs L a b hlen
    have hall := StackThreeSAT.exec_branchResult_true _ RegisteredPairMaps.secondProgram
      (clear (0:Fin 7)) ht' he
    refine ⟨3+s,out,?_,hall,by simpa using ho⟩
    unfold gateBound
    unfold RegisteredPairMaps.secondBound at hs
    omega
  | false =>
    have ht' : Exec (RegisteredBooleanWords.test (fun x _ => truth x))
        (RegisteredBooleanWords.test (fun x _ => truth x)).start (StackPair.unpacked a b) 3
        (false,StackPair.unpacked a b) := by simpa only [hv] using ht
    have he := exec_clear (0:Fin 7) (StackPair.unpacked a b)
    have hall := StackThreeSAT.exec_branchResult_false _ RegisteredPairMaps.secondProgram
      (clear (0:Fin 7)) ht' he
    refine ⟨_,_,?_,hall,by simp⟩
    simp only [StackPair.unpacked,StackPair.input]
    unfold gateBound
    simp
    omega

theorem gateWord_polyTime (truth : Bool → Bool) : PolyTime (gateWord truth) :=
  PairArithmetic.wordFunction_polyTime (gateProgram truth) gateEncoding _ gateBound
    (((PolynomialBound.constant 5).mul PolynomialBound.identity).add (PolynomialBound.constant 11))
    (gateProgram_runs truth)

/-- Word-level selection by the first bit of a computed control word. -/
def condWord (c f g : Word → Word) (w : Word) : Word :=
  appendWord (pairWith (fun w => gateWord (fun x => x) (pairWith c f w))
    (fun w => gateWord (fun x => !x) (pairWith c g w)) w)

theorem condWord_spec (c f g : Word → Word) (w : Word) :
    condWord c f g w=if (c w).headD false then f w else g w := by
  simp only [condWord,pairWith,appendWord_pair,gateWord_pair]
  cases (c w).headD false <;> simp

theorem condWord_polyTime (c f g : Word → Word)
    (hc : PolyTime c) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (condWord c f g) := by
  have h1 : PolyTime (fun w => gateWord (fun x => x) (pairWith c f w)) :=
    polyTime_comp (f:=pairWith c f) (g:=gateWord (fun x => x)) (gateWord_polyTime _)
      (pairWith_polyTime c f hc hf)
  have h2 : PolyTime (fun w => gateWord (fun x => !x) (pairWith c g w)) :=
    polyTime_comp (f:=pairWith c g) (g:=gateWord (fun x => !x)) (gateWord_polyTime _)
      (pairWith_polyTime c g hc hg)
  exact polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime _ _ h1 h2)

theorem condWord_length (c f g : Word → Word) (w : Word) :
    (condWord c f g w).length≤max (f w).length (g w).length := by
  rw [condWord_spec]
  split <;> omega

/-- Every fixed word is the output of a registered transducer. -/
def constWord (v : Word) (_ : Word) : Word := v

def bitWord (b : Bool) : Word → Word :=
  RegisteredBooleanWords.combine (fun _ _ => b)
    RegisteredBooleanWords.emptyWord RegisteredBooleanWords.emptyWord

theorem bitWord_spec (b : Bool) (w : Word) : bitWord b w=[b] := by
  simp [bitWord,RegisteredBooleanWords.combine_spec]

theorem bitWord_polyTime (b : Bool) : PolyTime (bitWord b) :=
  RegisteredBooleanWords.combine_polyTime _ _ _ RegisteredBooleanWords.emptyWord_polyTime
    RegisteredBooleanWords.emptyWord_polyTime

theorem constWord_polyTime (v : Word) : PolyTime (constWord v) := by
  induction v with
  | nil => exact RegisteredBooleanWords.emptyWord_polyTime
  | cons b v ih =>
    have h := polyTime_comp (g:=appendWord) appendWord_polyTime
      (pairWith_polyTime (bitWord b) (constWord v) (bitWord_polyTime b) ih)
    refine polyTime_congr (fun w => ?_) h
    simp [pairWith,bitWord_spec,constWord]

/-- Registered pairing of two fields computed from one input, restated for
terms built with `condWord` and `constWord`. -/
theorem pair_const_polyTime (v : Word) (f : Word → Word) (hf : PolyTime f) :
    PolyTime (fun w => pairWords v (f w)) :=
  pairWith_polyTime (constWord v) f (constWord_polyTime v) hf

end ConvexUnfolding.SectionF.RegisteredSelection
