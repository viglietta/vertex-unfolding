module

public import ConvexUnfolding.Machines.Arithmetic.RegisteredFactorPair

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Actual registered projections and duplication for binary arithmetic data.
The pairing closure executes counted copying, the inherited framing graph,
and normalized tape simulations; pairing is not a free machine primitive.
-/

@[expose] public section
namespace ConvexUnfolding.SectionE.RegisteredPairMaps

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set)
open ConvexUnfolding.TargetRuntime.BinaryArithmetic

def firstWord : Word → Word := PairArithmetic.wordFunction (fun a _ => a)
def secondWord : Word → Word := PairArithmetic.wordFunction (fun _ b => b)

@[simp] theorem firstWord_pair (a b : Word) : firstWord (pairWords a b)=a := by
  simp [firstWord]

@[simp] theorem secondWord_pair (a b : Word) : secondWord (pairWords a b)=b := by
  simp [secondWord]

theorem projections_malformed (w : Word) (h : StackPair.decodePair w=none) :
    firstWord w=[] ∧ secondWord w=[] := by
  simp [firstWord,secondWord,PairArithmetic.wordFunction,h]

def firstProgram : Program 6 Unit where
  start := ()
  code := fun _ => .halt true

theorem firstProgram_runs (L : Nat) (a b : Word) (_ : a.length+b.length≤L) :
    ∃t out, t≤1 ∧ Exec firstProgram firstProgram.start (StackPair.unpacked a b)
      t (true,out) ∧ out 0=a := by
  exact ⟨1,StackPair.unpacked a b,Nat.le_refl _,Exec.halt rfl,
    by simp [StackPair.unpacked,StackPair.input]⟩

def firstMachine : Machine := PairArithmetic.machine firstProgram Encoding.unit

theorem firstMachine_runs (w : Word) :
    ∃t tape, t≤PairArithmetic.registeredBudget firstProgram Encoding.unit (fun _ => 1) w.length ∧
      runInput firstMachine t w=some (true,tape) ∧ tape.output=firstWord w :=
  PairArithmetic.machine_runs firstProgram Encoding.unit (fun a _ => a) (fun _ => 1)
    firstProgram_runs w

theorem firstWord_polyTime : PolyTime firstWord :=
  PairArithmetic.wordFunction_polyTime firstProgram Encoding.unit (fun a _ => a) (fun _ => 1)
    (PolynomialBound.constant 1) firstProgram_runs

def secondProgram := seq (clear (0:Fin 7)) (copy (1:Fin 7) 0 2)
def secondEncoding := Encoding.bool.sum copyMapEncoding
def secondBound (L : Nat) := 5*L+8

theorem secondProgram_runs (L : Nat) (a b : Word) (hlen : a.length+b.length≤L) :
    ∃t out, t≤secondBound L ∧ Exec secondProgram secondProgram.start (StackPair.unpacked a b)
      t (true,out) ∧ out 0=b := by
  let r := StackPair.unpacked a b
  let mid := set r (0:Fin 7) []
  let out := set mid (0:Fin 7) b
  have hclear : Exec (clear (0:Fin 7)) false r (a.length+2) (true,mid) := by
    simpa [r,mid,StackPair.unpacked,StackPair.input] using exec_clear (0:Fin 7) r
  have hcopy := exec_copy (1:Fin 7) 0 2 (by decide) (by decide) (by decide) mid
    (by simp [mid,r,StackPair.unpacked,StackPair.input,StackPair.certificate])
  have hcopy' : Exec (copy (1:Fin 7) 0 2) (.inl false) mid (5*b.length+6) (true,out) := by
    simpa [out,mid,r,StackPair.unpacked,StackPair.input,StackPair.certificate] using hcopy
  exact ⟨a.length+2+(5*b.length+6),out,by unfold secondBound; omega,
    exec_seq _ _ hclear hcopy',by simp [out]⟩

theorem secondBound_polynomial : PolynomialBound secondBound :=
  ((PolynomialBound.constant 5).mul PolynomialBound.identity).add (PolynomialBound.constant 8)

def secondMachine : Machine := PairArithmetic.machine secondProgram secondEncoding

theorem secondMachine_runs (w : Word) :
    ∃t tape, t≤PairArithmetic.registeredBudget secondProgram secondEncoding secondBound w.length ∧
      runInput secondMachine t w=some (true,tape) ∧ tape.output=secondWord w :=
  PairArithmetic.machine_runs secondProgram secondEncoding (fun _ b => b) secondBound
    secondProgram_runs w

theorem secondWord_polyTime : PolyTime secondWord :=
  PairArithmetic.wordFunction_polyTime secondProgram secondEncoding (fun _ b => b) secondBound
    secondBound_polynomial secondProgram_runs

/-- Duplicate every literal bit; only its length is framed in unary. -/
def duplicate (w : Word) := pairWords w w
def duplicateProgram := seq (copy (0:Fin 7) 1 2) FactorPair.finish
def duplicateEncoding := copyMapEncoding.sum FactorPair.finishEncoding
def duplicateBound (L : Nat) := 27*L+34

theorem duplicateProgram_runs (w : Word) :
    ∃t out, t≤duplicateBound w.length ∧ Exec duplicateProgram duplicateProgram.start
      (StackPair.initial w) t (true,out) ∧ out 0=duplicate w := by
  let r := StackPair.initial w
  have hcopy := exec_copy (0:Fin 7) 1 2 (by decide) (by decide) (by decide) r
    (by simp [r,StackPair.initial,StackPair.input])
  have hmid : set r (1:Fin 7) w=StackPair.unpacked w w := by
    funext j
    by_cases h0 : j=0
    · subst j; simp [r,StackPair.initial,StackPair.unpacked,StackPair.input]
    · by_cases h1 : j=1
      · subst j; simp [r,StackPair.unpacked,StackPair.input,StackPair.certificate]
      · simp [r,StackMachine.set,StackPair.initial,StackPair.unpacked,StackPair.input,
          StackPair.certificate,h0,h1]
  have hcopy' : Exec (copy (0:Fin 7) 1 2) (.inl false) r (5*w.length+6)
      (true,StackPair.unpacked w w) := by
    simpa [r,StackPair.initial,StackPair.input,hmid] using hcopy
  obtain ⟨out,hfinish,hout⟩ := FactorPair.finish_runs w w
  have hall := exec_seq _ _ hcopy' hfinish
  refine ⟨duplicateBound w.length,out,Nat.le_refl _,?_,hout⟩
  have ht : 5*w.length+6+(11*w.length+11*w.length+28)=duplicateBound w.length := by
    unfold duplicateBound
    omega
  rw [ht] at hall
  exact hall

theorem duplicateBound_polynomial : PolynomialBound duplicateBound :=
  ((PolynomialBound.constant 27).mul PolynomialBound.identity).add (PolynomialBound.constant 34)

def duplicateStack : StackMachine.Machine := StackProgram.compile duplicateProgram duplicateEncoding
def duplicateMachine : Machine := StackCompile.compile duplicateStack
def duplicateRegisteredBudget (L : Nat) := StackCompile.budget duplicateStack L (duplicateBound L)

theorem duplicateStack_runs (w : Word) :
    ∃t out, t≤duplicateBound w.length ∧
      StackMachine.runInput duplicateStack t w=some (true,out) ∧ out 0=duplicate w := by
  obtain ⟨t,out,ht,he,ho⟩ := duplicateProgram_runs w
  exact ⟨t,out,ht,compile_exec duplicateEncoding he,ho⟩

theorem duplicateMachine_runs (w : Word) :
    ∃t tape, t≤duplicateRegisteredBudget w.length ∧
      runInput duplicateMachine t w=some (true,tape) ∧ tape.output=duplicate w := by
  obtain ⟨t,out,ht,he,ho⟩ := duplicateStack_runs w
  obtain ⟨s,tape,hs,hr,hout⟩ := StackCompile.simulate duplicateStack t w (true,out) he
  exact ⟨s,tape,Nat.le_trans hs (StackCompile.budget_mono duplicateStack w.length ht),
    hr,hout.trans ho⟩

theorem duplicate_polyTime : PolyTime duplicate :=
  StackCompile.polyTime_of_stack duplicateStack duplicateBound duplicateBound_polynomial
    duplicateStack_runs

/-- Pair both computed results on the same arbitrary input word. -/
def pairWith (f g : Word → Word) (w : Word) := pairWords (f w) (g w)

/-- This proof composes actual registered duplication with two actual
factor-pairing simulators. Both scratch cleanup and intermediate sizes are
already charged by those program theorems and registered composition. -/
theorem pairWith_polyTime (f g : Word → Word) (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (pairWith f g) := by
  have h := (FactorPair.wordFunction_polyTime g hg).comp
    ((FactorPair.wordFunction_polyTime f hf).comp duplicate_polyTime)
  change PolyTime (fun w => pairWords (f w) (g w))
  simpa only [Function.comp_def,duplicate,FactorPair.wordFunction_pair] using h

theorem projections_length (w : Word) :
    (firstWord w).length+(secondWord w).length≤w.length := by
  cases h : StackPair.decodePair w with
  | none => simp [firstWord,secondWord,PairArithmetic.wordFunction,h]
  | some p =>
    rcases p with ⟨a,b⟩
    have hw := (StackPair.decodePair_eq_some_iff w a b).mp h
    subst w
    rw [firstWord_pair,secondWord_pair]
    simp [pairWords]
    omega

end ConvexUnfolding.SectionE.RegisteredPairMaps
