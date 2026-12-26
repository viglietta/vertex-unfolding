import Bridge.GateBit
import Bridge.ExchangeScan

namespace Bridge.GateBit.Scan
open Complexity Complexity.StackProgram
open Complexity.StackMachine (set branch)
open Complexity.StackPair (unpacked)
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ExchangeScan (State advance scan)

def stateEncoding : Encoding State where
  states := 4
  encode
    | .clear => 0
    | .lost => 1
    | .added => 2
    | .both => 3
    | .reject => 4
  decode i :=
    if i = 0 then .clear else if i = 1 then .lost else if i = 2 then .added
    else if i = 3 then .both else .reject
  decode_encode := by intro q; cases q <;> rfl

abbrev Label := Sum (Sum State State)
  (Sum (Sum State State) (Sum Bool (Sum Bool Unit)))

def encoding : Encoding Label :=
  (stateEncoding.sum stateEncoding).sum ((stateEncoding.sum stateEncoding).sum
    (Encoding.bool.sum (Encoding.bool.sum Encoding.unit)))

def left (s : State) : Label := .inl (.inl s)
def empty (s : State) : Label := .inl (.inr s)
def zero (s : State) : Label := .inr (.inl (.inl s))
def one (s : State) : Label := .inr (.inl (.inr s))
def discard (second : Bool) : Label := .inr (.inr (.inl second))
def emit (b : Bool) : Label := .inr (.inr (.inr (.inl b)))
def stop : Label := .inr (.inr (.inr (.inr ())))

def program : Program 6 Label where
  start := left .clear
  code
    | .inl (.inl s) => .pop 0 (empty s) (zero s) (one s)
    | .inl (.inr s) =>
      .pop 1 (emit (decide (s = .both))) (discard true) (discard true)
    | .inr (.inl (.inl s)) =>
      .pop 1 (discard false) (left (advance s false false)) (left (advance s false true))
    | .inr (.inl (.inr s)) =>
      .pop 1 (discard false) (left (advance s true false)) (left (advance s true true))
    | .inr (.inr (.inl i)) =>
      .pop (if i then 1 else 0) (emit false) (discard i) (discard i)
    | .inr (.inr (.inr (.inl b))) => .push 0 b stop
    | .inr (.inr (.inr (.inr _))) => .halt true

private theorem set_left (a b x : Word) : set (unpacked a b) 0 x = unpacked x b := by
  funext i
  by_cases h : i = 0 <;> simp [StackMachine.set,unpacked,StackPair.input,h]

private theorem set_right (a b x : Word) : set (unpacked a b) 1 x = unpacked a x := by
  funext i
  by_cases h : i = 1
  · subst i
    rfl
  · simp [StackMachine.set,unpacked,StackPair.certificate,h]

private theorem emit_runs (b : Bool) :
    Exec program (emit b) (unpacked [] []) 2 (true,unpacked [b] []) := by
  refine Exec.next (q' := stop) (r' := unpacked [b] []) ?_ (.halt rfl)
  exact congrArg (fun x => Sum.inr (stop,x)) (set_left [] [] [b])

private theorem discard_left (a : Word) :
    Exec program (discard false) (unpacked a []) (a.length+3)
      (true,unpacked [false] []) := by
  induction a with
  | nil =>
    refine Exec.next ?_ (emit_runs false)
    exact congrArg (fun x => Sum.inr (emit false,x)) (set_left [] [] [])
  | cons i a ih =>
    rw [List.length_cons,Nat.add_right_comm a.length 1 3]
    refine Exec.next ?_ ih
    cases i <;> exact congrArg (fun x => Sum.inr (discard false,x)) (set_left _ [] a)

private theorem discard_right (b : Word) :
    Exec program (discard true) (unpacked [] b) (b.length+3)
      (true,unpacked [false] []) := by
  induction b with
  | nil =>
    refine Exec.next ?_ (emit_runs false)
    exact congrArg (fun x => Sum.inr (emit false,x)) (set_right [] [] [])
  | cons i b ih =>
    rw [List.length_cons,Nat.add_right_comm b.length 1 3]
    refine Exec.next ?_ ih
    cases i <;> exact congrArg (fun x => Sum.inr (discard true,x)) (set_right [] _ b)

private theorem pop_left (s : State) (a b : Word) :
    StackProgram.step program (left s) (unpacked a b) =
      .inr (branch a (empty s) (zero s) (one s),unpacked a.tail b) :=
  congrArg (fun x => Sum.inr (branch a (empty s) (zero s) (one s),x)) (set_left a b a.tail)

private theorem pop_empty (s : State) (b : Word) :
    StackProgram.step program (empty s) (unpacked [] b) =
      .inr (branch b (emit (decide (s = .both))) (discard true) (discard true),unpacked [] b.tail) :=
  congrArg (fun x => Sum.inr (branch b (emit (decide (s = .both)))
    (discard true) (discard true),x)) (set_right [] b b.tail)

private theorem pop_right (s : State) (i : Bool) (a b : Word) :
    StackProgram.step program (branch (i::a) (empty s) (zero s) (one s)) (unpacked a b) =
      .inr (branch b (discard false) (left (advance s i false)) (left (advance s i true)),
        unpacked a b.tail) := by
  cases i <;> exact congrArg (fun x => Sum.inr (branch b (discard false)
    (left (advance s _ false)) (left (advance s _ true)),x)) (set_right a b b.tail)

theorem runs (s : State) (a b : Word) :
    Exec program (left s) (unpacked a b) (a.length+b.length+4)
      (true,unpacked [decide (ExchangeScan.run s a b = .both)] []) := by
  induction a generalizing s b with
  | nil =>
    cases b with
    | nil => exact .next (pop_left s [] []) (.next (pop_empty s []) (emit_runs _))
    | cons j b =>
      rw [List.length_nil,Nat.zero_add,List.length_cons,
        show b.length+1+4 = b.length+3+1+1 by omega]
      cases j <;> exact .next (pop_left s [] _) (.next (pop_empty s _) (discard_right b))
  | cons i a ih =>
    cases b with
    | nil =>
      rw [List.length_nil,Nat.add_zero,List.length_cons,
        show a.length+1+4 = a.length+3+1+1 by omega]
      exact .next (pop_left s (i::a) []) (.next (pop_right s i a []) (discard_left a))
    | cons j b =>
      rw [List.length_cons,List.length_cons,
        show a.length+1+(b.length+1)+4 = a.length+b.length+4+1+1 by omega]
      cases j <;> exact .next (pop_left s (i::a) _)
        (.next (pop_right s i a _) (ih (advance s i _) b))

def word := PairArithmetic.wordFunction (fun a b => [scan a b])

theorem spec (a b : Word) : word (pairWords a b) = [scan a b] :=
  PairArithmetic.wordFunction_pair _ _ _

theorem poly : PolyTime word := by
  apply PairArithmetic.wordFunction_polyTime program encoding _ (fun L => L+4)
    (PolynomialBound.identity.add (PolynomialBound.constant 4))
  intro L a b h
  exact ⟨a.length+b.length+4,unpacked [scan a b] [],by omega,runs .clear a b,rfl⟩

end Bridge.GateBit.Scan
