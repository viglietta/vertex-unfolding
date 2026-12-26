module

public import ConvexUnfolding.Machines.ParserCorrectness
public import Complexity.StackThreeSAT
public import Complexity.StackCompile

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The actual registered single-tape unary-SAT to CNS-v1 transducer. Its runtime
bound follows from primitive stack execution, initialization, controller
simulation, and physical tape-output extraction in the unchanged foundation.
-/

@[expose] public section
namespace ConvexUnfolding.MachineCounting.Serializer

open Complexity Complexity.StackProgram Complexity.StackWords Complexity.StackTableauArithmetic
open Complexity.StackMachine (Registers set)
open Complexity.StackThreeSAT (prependWord prependWordEncoding exec_prependWord
  branchResult exec_branchResult_true exec_branchResult_false)

abbrev SuccessLabel := Sum (Fin 4)
  (Sum PrependNatLabel (Fin (BinarySource.magic.length+1)))

def finishSuccess : Program 10 SuccessLabel :=
  seq (transfer output input)
    (seq (prependNat maximum input scratch) (prependWord input BinarySource.magic))

def successEncoding : Encoding SuccessLabel :=
  (Encoding.fin 3).sum (prependNatEncoding.sum (prependWordEncoding BinarySource.magic))

def successFinish (r : Store) : Store := set (set r output []) input
  (BinarySource.magic++SAT.writeNat (r maximum).length++(r output).reverse)

def successTime (r : Store) : Nat := 2*(r output).length+5*(r maximum).length+41

theorem finishSuccess_exec (r : Store) (hi : r input=[]) (hs : r scratch=[]) :
    Exec finishSuccess finishSuccess.start r (successTime r) (true,successFinish r) := by
  let r₁ := set (set r output []) input ((r output).reverse++r input)
  let r₂ := set r₁ input (SAT.writeNat (r₁ maximum).length++r₁ input)
  have htr := exec_transfer output input (by decide) r
  have hhead := exec_prependNat maximum input scratch (by decide) (by decide) (by decide)
    r₁ (by simpa [r₁] using hs)
  have hmagic := exec_prependWord input BinarySource.magic r₂
  have hall := exec_seq (transfer output input)
    (seq (prependNat maximum input scratch) (prependWord input BinarySource.magic))
    htr (exec_seq (prependNat maximum input scratch) (prependWord input BinarySource.magic) hhead hmagic)
  have hout : set r₂ input (BinarySource.magic++r₂ input)=successFinish r := by
    simp [successFinish,r₂,r₁,hi,List.append_assoc]
  have htime : 2*(r output).length+2+(5*(r₁ maximum).length+6+(BinarySource.magic.length+1))=
      successTime r := by simp [successTime,r₁,BinarySource.magic_length]; omega
  rw [hout,htime] at hall
  exact hall

abbrev TransformLabel := Sum ParseLabel (Sum SuccessLabel Bool)
def transform : Program 10 TransformLabel := branchResult parseCNF finishSuccess (clear input)
def transformEncoding : Encoding TransformLabel :=
  parseEncoding.sum (successEncoding.sum Encoding.bool)

def transformedWord (r : Store) : Word :=
  match parseStep r with
  | none => []
  | some out => BinarySource.magic++SAT.writeNat (out maximum).length++(out output).reverse

def transformBudget (B : Nat) : Nat := 8*parseBudget B+7*B+41

theorem transform_exec (B : Nat) (r : Store) (h : Bounded B r)
    (hinit : ∀ j, (r j).length≤B) :
    ∃ time out, time≤transformBudget B ∧
      Exec transform transform.start r time (true,out) ∧ out input=transformedWord r := by
  obtain ⟨time,b,mid,ht,he,hsem,hgood⟩ := parseCNF_runs B r h
  have hsize := Complexity.StackThreeSAT.exec_length_le parseCNF parseEncoding he B hinit
  cases hp : parseStep r with
  | none =>
    have hb : b=false := by simpa [Realizes,hp] using hsem
    subst b
    have hclear := exec_clear input mid
    have hall := exec_branchResult_false parseCNF finishSuccess (clear input) he hclear
    refine ⟨time+((mid input).length+2),set mid input [],?_,hall,?_⟩
    · have hs:=hsize input
      change (mid input).length≤B+time at hs
      unfold transformBudget
      omega
    · simp [transformedWord,hp]
  | some q =>
    have hmid : b=true ∧ mid=q := by simpa [Realizes,hp] using hsem
    obtain ⟨rfl,rfl⟩ := hmid
    obtain ⟨hbm,hmi⟩ := hgood rfl
    have hfinish := finishSuccess_exec mid hmi hbm.clean.scratch_nil
    have hall := exec_branchResult_true parseCNF finishSuccess (clear input) he hfinish
    refine ⟨time+successTime mid,successFinish mid,?_,hall,?_⟩
    · have ho:=hsize output
      have hm:=hsize maximum
      change (mid output).length≤B+time at ho
      change (mid maximum).length≤B+time at hm
      unfold transformBudget successTime
      omega
    · simp [successFinish,transformedWord,hp]

def initialRegisters (w : Word) : Store := fun j=>if j=input then w else []

theorem initial_bounded (w : Word) : Bounded w.length (initialRegisters w) := by
  constructor
  · constructor <;> simp [initialRegisters]
  · simp [initialRegisters]
  · simp [initialRegisters]
  · simp [initialRegisters]
  · simp [initialRegisters]
  · simp [initialRegisters]

theorem transformedWord_eq (w : Word) : transformedWord (initialRegisters w)=unaryToCNS w := by
  have hview := parseStep_view (initialRegisters w)
  cases hp : parseStep (initialRegisters w) with
  | none =>
    cases hd : SAT.decode w with
    | none => simp [transformedWord,unaryToCNS,hp,hd]
    | some f => simp [hp,initialRegisters,hd] at hview
  | some out =>
    cases hd : SAT.decode w with
    | none => simp [hp,initialRegisters,hd] at hview
    | some f =>
      have hv : view out=⟨[],SAT.variableBound f,(encodedBody f).reverse⟩ := by
        simpa [hp,initialRegisters,hd] using hview
      have hvars := congrArg View.variables hv
      have hout := congrArg View.emitted hv
      change (out maximum).length=SAT.variableBound f at hvars
      change out output=(encodedBody f).reverse at hout
      simp [transformedWord,hp,unaryToCNS,hd,hvars,hout,encodedBody,BinarySource.encode,
        Complexity.StackParse.writeNat_eq,List.append_assoc]

theorem serializer_exec (w : Word) :
    ∃ time out, time≤transformBudget w.length ∧
      Exec transform transform.start (initialRegisters w) time (true,out) ∧ out input=unaryToCNS w := by
  have hi : ∀ j, (initialRegisters w j).length≤w.length := by
    intro j
    by_cases hj : j=input <;> simp [initialRegisters,hj]
  obtain ⟨time,out,ht,he,ho⟩ := transform_exec w.length (initialRegisters w) (initial_bounded w) hi
  exact ⟨time,out,ht,he,ho.trans (transformedWord_eq w)⟩

theorem clauseBudget_polynomial : PolynomialBound clauseBudget :=
  (((PolynomialBound.identity.mul
    (((PolynomialBound.constant 45).mul PolynomialBound.identity).add (PolynomialBound.constant 81))).add
      ((PolynomialBound.constant 32).mul PolynomialBound.identity)).add (PolynomialBound.constant 43))

theorem parseBudget_polynomial : PolynomialBound parseBudget :=
  ((PolynomialBound.identity.mul (clauseBudget_polynomial.add (PolynomialBound.constant 1))).add
    ((PolynomialBound.constant 32).mul PolynomialBound.identity)).add (PolynomialBound.constant 45)

theorem transformBudget_polynomial : PolynomialBound transformBudget :=
  (((PolynomialBound.constant 8).mul parseBudget_polynomial).add
    ((PolynomialBound.constant 7).mul PolynomialBound.identity)).add (PolynomialBound.constant 41)

def stackMachine : StackMachine.Machine := StackProgram.compile transform transformEncoding

theorem stackMachine_bounded_correct (w : Word) :
    ∃ time out, time≤transformBudget w.length ∧
      StackMachine.runInput stackMachine time w=some (true,out) ∧ out 0=unaryToCNS w := by
  obtain ⟨time,out,ht,he,ho⟩ := serializer_exec w
  have hm := StackProgram.compile_exec transformEncoding he
  exact ⟨time,out,ht,hm,ho⟩

def machine : Machine := StackCompile.compile stackMachine

def registeredBudget (n : Nat) : Nat := StackCompile.budget stackMachine n (transformBudget n)

theorem registeredBudget_polynomial : PolynomialBound registeredBudget :=
  StackCompile.polynomialBound_budget stackMachine transformBudget transformBudget_polynomial

/-- Physical single-tape output and runtime, on every binary input word. -/
theorem machine_bounded_correct (w : Word) :
    ∃ time tape, time≤registeredBudget w.length ∧
      runInput machine time w=some (true,tape) ∧ tape.output=unaryToCNS w := by
  obtain ⟨time,out,ht,he,ho⟩ := stackMachine_bounded_correct w
  obtain ⟨steps,tape,hs,hr,hout⟩ := StackCompile.simulate stackMachine time w (true,out) he
  exact ⟨steps,tape,Nat.le_trans hs (StackCompile.budget_mono stackMachine w.length ht),hr,hout.trans ho⟩

/-- The original registered complexity predicate, proved through the concrete
single-tape serializer, with no assumed compilation or runtime field. -/
theorem unaryToCNS_polyTime : PolyTime unaryToCNS := by
  obtain ⟨c,k,hbound⟩ := registeredBudget_polynomial
  refine ⟨machine,c,k,?_⟩
  intro w
  obtain ⟨time,tape,ht,he,ho⟩ := machine_bounded_correct w
  exact ⟨time,tape,Nat.le_trans ht (hbound w.length),he,ho⟩

end ConvexUnfolding.MachineCounting.Serializer
