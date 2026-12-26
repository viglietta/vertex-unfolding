module

public import ConvexUnfolding.Machines.RegisteredPairMaps

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Registered bounded iteration. On paired input `(state, counter)` the stack
program pops one counter cell per round and runs the inherited normalized
simulator of a supplied registered transducer on the state register, with
the remaining counter kept in a disjoint register. Each round's simulated
steps, scratch cleanup and loop control are counted.

The closure theorem needs an explicit polynomial bound on every intermediate
state on every input word: iteration of a polynomial-time map can otherwise
square a length at each round. The bound is a hypothesis about the iterated
function, not about any eventual acceptance.
-/

@[expose] public section
namespace ConvexUnfolding.SectionF.RegisteredIteration

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set)
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionE

/-- `iter f n a` applies `f` exactly `n` times, innermost first. -/
def iter (f : Word → Word) : Nat → Word → Word
  | 0, a => a
  | n+1, a => iter f n (f a)

@[simp] theorem iter_zero (f : Word → Word) (a : Word) : iter f 0 a=a := rfl
theorem iter_succ (f : Word → Word) (n : Nat) (a : Word) : iter f (n+1) a=iter f n (f a) := rfl

theorem iter_succ_outer (f : Word → Word) (n : Nat) (a : Word) :
    iter f (n+1) a=f (iter f n a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [iter_succ,ih (f a)]; rfl

/-- Iterate once for each cell of the counter word; its bit values are ignored. -/
def iterateWord (f : Word → Word) : Word → Word :=
  PairArithmetic.wordFunction (fun a b => iter f b.length a)

@[simp] theorem iterateWord_pair (f : Word → Word) (a b : Word) :
    iterateWord f (pairWords a b)=iter f b.length a := by simp [iterateWord]

theorem iterateWord_malformed (f : Word → Word) (w : Word) (h : StackPair.decodePair w=none) :
    iterateWord f w=[] := by simp [iterateWord,PairArithmetic.wordFunction,h]

def body (M : Machine) := CNSVerifier.liftProgram FactorPair.simulatorSlot (TapeToStacks.normalized M)
def program (M : Machine) := whileCounter (1:Fin 7) (body M)
def encoding (M : Machine) := Encoding.bool.sum (TapeToStacks.normalEncoding M)

/-- Counted cost of one round at state size at most `B`. -/
def roundCost (c k B : Nat) : Nat := 18*(B+powerBound c k B+2)+1

theorem unpacked_pop (a : Word) (xs : Word) (x : Bool) :
    set (StackPair.unpacked a (x::xs)) (1:Fin 7) xs=StackPair.unpacked a xs := by
  funext j
  by_cases h1 : j=1
  · subst j; simp [StackPair.unpacked,StackPair.input,StackPair.certificate]
  · by_cases h0 : j=0 <;>
      simp [StackMachine.set,StackPair.unpacked,StackPair.input,StackPair.certificate,h0,h1]

/-- The whole loop, by induction on the literal counter. Every intermediate
state is at most `B` cells, so every simulated round fits the same clock. -/
theorem loop_runs (M : Machine) (c k : Nat) (f : Word → Word)
    (hM : ∀a, ∃t tape, t≤powerBound c k a.length ∧
      runInput M t a=some (true,tape) ∧ tape.output=f a) (B : Nat) :
    ∀(b a : Word), (∀i, i≤b.length → (iter f i a).length≤B) →
      ∃t, t≤b.length*roundCost c k B+2 ∧
        Exec (program M) (program M).start (StackPair.unpacked a b) t
          (true,StackPair.unpacked (iter f b.length a) []) := by
  intro b
  induction b with
  | nil =>
    intro a _
    exact ⟨2,by omega,exec_whileCounter_done (1:Fin 7) (body M) (StackPair.unpacked a [])
      (by simp [StackPair.unpacked,StackPair.input,StackPair.certificate])⟩
  | cons x xs ih =>
    intro a hsize
    obtain ⟨fuel,tape,hfuel,hrun,hout⟩ := hM a
    have ha : a.length≤B := hsize 0 (Nat.zero_le _)
    obtain ⟨t,ht,hsim⟩ := FactorPair.simulate_runs M fuel a xs tape hrun
    rw [hout] at hsim
    have hnext : ∀i, i≤xs.length → (iter f i (f a)).length≤B := by
      intro i hi
      exact hsize (i+1) (by simp only [List.length_cons]; omega)
    obtain ⟨s,hs,hrest⟩ := ih (f a) hnext
    have hr : (StackPair.unpacked a (x::xs)) (1:Fin 7)=x::xs := by
      simp [StackPair.unpacked,StackPair.input,StackPair.certificate]
    have hbody : Exec (body M) (body M).start
        (set (StackPair.unpacked a (x::xs)) (1:Fin 7) xs) t
        (true,StackPair.unpacked (f a) xs) := by
      rw [unpacked_pop]
      exact hsim
    have hall := exec_whileCounter_next (1:Fin 7) (body M) hr hbody hrest
    have hpow := powerBound_mono c k ha
    refine ⟨t+s+1,?_,hall⟩
    have hround : t+1≤roundCost c k B := by
      unfold roundCost
      omega
    simp only [List.length_cons,Nat.succ_mul]
    omega

def bound (c k : Nat) (S : Nat → Nat) (L : Nat) : Nat := L*roundCost c k (S L)+2

theorem bound_polynomial (c k : Nat) (S : Nat → Nat) (hS : PolynomialBound S) :
    PolynomialBound (bound c k S) := by
  have hpow := (PolynomialBound.power c k).comp hS
  have hround : PolynomialBound (fun L => roundCost c k (S L)) :=
    ((PolynomialBound.constant 18).mul
      ((hS.add hpow).add (PolynomialBound.constant 2))).add (PolynomialBound.constant 1)
  exact (PolynomialBound.identity.mul hround).add (PolynomialBound.constant 2)

theorem program_runs (M : Machine) (c k : Nat) (f : Word → Word)
    (hM : ∀a, ∃t tape, t≤powerBound c k a.length ∧
      runInput M t a=some (true,tape) ∧ tape.output=f a)
    (S : Nat → Nat)
    (hsize : ∀(L : Nat) (a b : Word), a.length+b.length≤L → ∀i, i≤b.length →
      (iter f i a).length≤S L)
    (L : Nat) (a b : Word) (hlen : a.length+b.length≤L) :
    ∃t out, t≤bound c k S L ∧
      Exec (program M) (program M).start (StackPair.unpacked a b) t (true,out) ∧
      out 0=iter f b.length a := by
  obtain ⟨t,ht,he⟩ := loop_runs M c k f hM (S L) b a (hsize L a b hlen)
  refine ⟨t,_,?_,he,by simp [StackPair.unpacked,StackPair.input]⟩
  have hb : b.length≤L := by omega
  have hmul := Nat.mul_le_mul_right (roundCost c k (S L)) hb
  unfold bound
  omega

/-- Bounded iteration of a registered transducer is registered polynomial
time, for a counter supplied as a word, whenever every intermediate state has
polynomially bounded length on every input. -/
theorem iterateWord_polyTime (f : Word → Word) (hf : PolyTime f)
    (S : Nat → Nat) (hS : PolynomialBound S)
    (hsize : ∀(L : Nat) (a b : Word), a.length+b.length≤L → ∀i, i≤b.length →
      (iter f i a).length≤S L) :
    PolyTime (iterateWord f) := by
  obtain ⟨M,c,k,hM⟩ := hf
  exact PairArithmetic.wordFunction_polyTime (program M) (encoding M)
    (fun a b => iter f b.length a) (bound c k S) (bound_polynomial c k S hS)
    (program_runs M c k f hM S hsize)

/-- A step that never lengthens its state needs no separate size argument. -/
theorem iterateWord_polyTime_of_nonexpanding (f : Word → Word) (hf : PolyTime f)
    (hle : ∀a, (f a).length≤a.length) : PolyTime (iterateWord f) := by
  apply iterateWord_polyTime f hf (fun L => L) PolynomialBound.identity
  intro L a b hlen i _
  have hi : ∀i a, (iter f i a).length≤a.length := by
    intro i
    induction i with
    | zero => intro a; exact Nat.le_refl _
    | succ i ih => intro a; exact Nat.le_trans (ih (f a)) (hle a)
  have := hi i a
  omega

/-- A step adding at most `d` cells per round has linearly bounded states. -/
theorem iterateWord_polyTime_of_additive (f : Word → Word) (hf : PolyTime f) (d : Nat)
    (hle : ∀a, (f a).length≤a.length+d) : PolyTime (iterateWord f) := by
  apply iterateWord_polyTime f hf (fun L => L+d*L)
    (PolynomialBound.identity.add ((PolynomialBound.constant d).mul PolynomialBound.identity))
  intro L a b hlen i hib
  have hi : ∀i a, (iter f i a).length≤a.length+d*i := by
    intro i
    induction i with
    | zero => intro a; simp
    | succ i ih =>
      intro a
      have h1 := ih (f a)
      have h2 := hle a
      have h3 : d*(i+1)=d*i+d := Nat.mul_succ d i
      change (iter f i (f a)).length≤a.length+d*(i+1)
      omega
  have h1 := hi i a
  have h2 : d*i≤d*L := Nat.mul_le_mul_left d (by omega)
  omega

/-- Iteration with the initial state and the counter both computed from the
same input by registered transducers. -/
def iterateWith (f init count : Word → Word) (w : Word) : Word :=
  iter f (count w).length (init w)

theorem iterateWith_eq (f init count : Word → Word) (w : Word) :
    iterateWith f init count w=iterateWord f (RegisteredPairMaps.pairWith init count w) := by
  simp [iterateWith,RegisteredPairMaps.pairWith]

theorem iterateWith_polyTime (f init count : Word → Word)
    (hiter : PolyTime (iterateWord f)) (hinit : PolyTime init) (hcount : PolyTime count) :
    PolyTime (iterateWith f init count) := by
  have h := polyTime_comp (f:=RegisteredPairMaps.pairWith init count) (g:=iterateWord f) hiter
    (RegisteredPairMaps.pairWith_polyTime init count hinit hcount)
  exact polyTime_congr (fun w => (iterateWith_eq f init count w).symm) h

end ConvexUnfolding.SectionF.RegisteredIteration
