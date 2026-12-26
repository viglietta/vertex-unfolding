module

public import ConvexUnfolding.Machines.Verifier.Loops
public import ConvexUnfolding.Formula.CNSHeader
public import Complexity.StackCompile

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The complete registered machine: length budget, paired-input unpacking,
literal CNS header, bounded formula verification, and a total polynomial
clock on every word. The final independent parser semantics is attached in
the counting endpoint module.
-/

@[expose] public section
namespace ConvexUnfolding.CNSVerifier.Full

open Complexity Complexity.StackProgram Complexity.StackWords Complexity.StackPair
open Complexity.StackMachine (set)

def initialRegisters (word : Word) : Store := fun j=>if j=source then word else []
def preparedRegisters (word : Word) : Store := set (initialRegisters word) global (unary word.length)
def unpackedRegisters (B : Nat) (bits witness : Word) : Store :=
  fun j=>if j=source then bits else if j=certificate then witness else if j=global then unary B else []

def prepare := seq (length source global scratch) (liftProgram pairEmbedding StackPair.unpack)
def prepareEncoding := copyMapEncoding.sum StackPair.unpackEncoding
def prepareCost (n : Nat) := 9*n+14

def PrepareResult (word : Word) (b : Bool) (out : Store) : Prop :=
  match decodePair word with
  | none => b=false
  | some (bits,witness) => b=true ∧ out=unpackedRegisters word.length bits witness

theorem prepared_pull (word : Word) : pull pairEmbedding (preparedRegisters word)=StackPair.initial word := by
  simp [funext_iff,Fin.forall_fin_succ,pull,pairEmbedding,preparedRegisters,initialRegisters,
    StackPair.initial,StackPair.input]

theorem unpacked_eq (word bits witness : Word) (out : Store)
    (hp : pull pairEmbedding out=StackPair.unpacked bits witness)
    (hf : Frame pairEmbedding (preparedRegisters word) out) :
    out=unpackedRegisters word.length bits witness := by
  have h0:=congrArg (fun q : StackPair.R=>q 0) hp
  have h1:=congrArg (fun q : StackPair.R=>q 1) hp
  have h2:=congrArg (fun q : StackPair.R=>q 2) hp
  have h3:=congrArg (fun q : StackPair.R=>q 3) hp
  have h4:=congrArg (fun q : StackPair.R=>q 4) hp
  have h5:=congrArg (fun q : StackPair.R=>q 5) hp
  have h6:=congrArg (fun q : StackPair.R=>q 6) hp
  change out 0=bits at h0
  change out 1=witness at h1
  change out 2=[] at h2
  change out 3=[] at h3
  change out 4=[] at h4
  change out 5=[] at h5
  change out 6=[] at h6
  have h7:=hf 7 (by decide)
  have h8:=hf 8 (by decide)
  have h9:=hf 9 (by decide)
  have h10:=hf 10 (by decide)
  have h11:=hf 11 (by decide)
  have h12:=hf 12 (by decide)
  simp_all [funext_iff,Fin.forall_fin_succ,unpackedRegisters,preparedRegisters,initialRegisters]

theorem prepare_runs (word : Word) :
    ∃ time b out, time≤prepareCost word.length ∧
      Exec prepare prepare.start (initialRegisters word) time (b,out) ∧ PrepareResult word b out := by
  have hlen:=exec_length source global scratch (by decide) (by decide) (by decide)
    (initialRegisters word) (by simp [initialRegisters])
  have hcost : (initialRegisters word global).length+5*(initialRegisters word source).length+6=
      5*word.length+6 := by simp [initialRegisters]
  have hready : set (initialRegisters word) global (unary (initialRegisters word source).length)=
      preparedRegisters word := by simp [preparedRegisters,initialRegisters]
  rw [hcost,hready] at hlen
  obtain ⟨time,lowout,ht,he,hs⟩:=StackPair.unpack_runs word
  obtain ⟨out,hel,hpull,hframe⟩:=lift_exec pairEmbedding pairEmbedding_injective he
    (preparedRegisters word) (prepared_pull word)
  have hall:=exec_seq (length source global scratch) (liftProgram pairEmbedding StackPair.unpack) hlen hel
  refine ⟨5*word.length+6+time,(decodePair word).isSome,out,by unfold prepareCost; omega,hall,?_⟩
  cases hp : decodePair word with
  | none => simp [PrepareResult,hp]
  | some pair =>
    obtain ⟨bits,witness⟩:=pair
    have ho : pull pairEmbedding out=StackPair.unpacked bits witness := hpull.trans (hs bits witness hp)
    simp only [PrepareResult,hp,Option.isSome_some]
    exact ⟨True.intro,unpacked_eq word bits witness out ho hframe⟩

theorem unpacked_bounded (B : Nat) (bits witness : Word)
    (hb : bits.length≤B) (hw : witness.length≤B) : Bounded B (unpackedRegisters B bits witness) := by
  constructor
  · constructor <;> simp [unpackedRegisters]
  · simpa [unpackedRegisters] using hw
  · simpa [unpackedRegisters] using hb
  · simp [unpackedRegisters]
  · simp [unpackedRegisters]
  · simp [unpackedRegisters]
  · simp [unpackedRegisters]

theorem Bounded.header {B : Nat} {r : Store} (h : Bounded B r) (tail : Word)
    (hp : headerExpected r=some tail) : Bounded B (set (set r source tail) work []) := by
  have hword:=(headerExpected_correct r tail).mp hp
  have hlen:=congrArg List.length hword
  simp only [List.length_append,List.length_cons,List.length_replicate] at hlen
  have hs : tail.length+(r flag).length≤B := by have hh:=h.source_flag; omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rcases h.clean with ⟨h1,h2,h3,h4,h5,h6⟩
    constructor <;> simp_all
  · simpa using h.certificate_le
  · simpa using hs
  · simpa using h.outer_le
  · simpa using h.inner_le
  · simpa using h.budget_le
  · simpa using h.global_eq

def verifyCNS := seq header body
def verifyEncoding := headerEncoding.sum bodyEncoding
def verifyCost (B : Nat) := 7*B+74+bodyCost B

def verifyExpected (B : Nat) (r : Store) : Option Store := do
  let tail ← headerExpected r
  bodyStep B (set (set r source tail) work [])

theorem verifyCNS_runs (B : Nat) (r : Store) (h : Bounded B r) :
    ∃ time b out, time≤verifyCost B ∧ Exec verifyCNS verifyCNS.start r time (b,out) ∧
      Realizes (verifyExpected B r) b out := by
  obtain ⟨th,b,mid,hth,heh,hsh⟩:=header_runs r h.clean.scratch_nil
  have htime : th≤7*B+74 := by
    have hc:=h.certificate_le
    unfold headerTime at hth
    rw [h.clean.work_nil,List.length_nil] at hth
    omega
  cases hp : headerExpected r with
  | none =>
    have hb : b=false := by simpa [HeaderResult,hp] using hsh
    subst b
    exact ⟨th,false,mid,by unfold verifyCost; omega,exec_seq_failure header body heh,
      by simp [Realizes,verifyExpected,hp]⟩
  | some tail =>
    have hmid : b=true ∧ mid=set (set r source tail) work [] := by simpa [HeaderResult,hp] using hsh
    obtain ⟨rfl,rfl⟩:=hmid
    obtain ⟨tb,b,out,htb,heb,hsb,_⟩:=body_runs B _ (h.header tail hp)
    have hall:=exec_seq header body heh heb
    exact ⟨th+tb,b,out,by unfold verifyCost; omega,hall,by simpa [verifyExpected,hp] using hsb⟩

def complete := seq prepare verifyCNS
def completeEncoding := prepareEncoding.sum verifyEncoding
def completeCost (n : Nat) := prepareCost n+verifyCost n

def expected (word : Word) : Option Store := do
  let (bits,witness) ← decodePair word
  verifyExpected word.length (unpackedRegisters word.length bits witness)

theorem complete_runs (word : Word) :
    ∃ time b out, time≤completeCost word.length ∧
      Exec complete complete.start (initialRegisters word) time (b,out) ∧ Realizes (expected word) b out := by
  obtain ⟨tp,b,mid,htp,hep,hsp⟩:=prepare_runs word
  cases hp : decodePair word with
  | none =>
    have hb : b=false := by simpa [PrepareResult,hp] using hsp
    subst b
    exact ⟨tp,false,mid,by unfold completeCost; omega,exec_seq_failure prepare verifyCNS hep,
      by simp [Realizes,expected,hp]⟩
  | some pair =>
    obtain ⟨bits,witness⟩:=pair
    have hmid : b=true ∧ mid=unpackedRegisters word.length bits witness := by
      simpa [PrepareResult,hp] using hsp
    obtain ⟨rfl,rfl⟩:=hmid
    have hword:=(decodePair_eq_some_iff word bits witness).mp hp
    have hb : bits.length≤word.length := by simp [hword,pairWords]
    have hw : witness.length≤word.length := by simp [hword,pairWords]; omega
    obtain ⟨tv,b,out,htv,hev,hsv⟩:=verifyCNS_runs word.length _ (unpacked_bounded _ bits witness hb hw)
    have hall:=exec_seq prepare verifyCNS hep hev
    exact ⟨tp+tv,b,out,by unfold completeCost; omega,hall,by simpa [expected,hp] using hsv⟩

theorem gammaCost_polynomial : PolynomialBound gammaCost :=
  (((PolynomialBound.constant 8).mul PolynomialBound.identity).add (PolynomialBound.constant 8)).add
    ((PolynomialBound.identity.add (PolynomialBound.constant 1)).mul
      (((PolynomialBound.constant 8).mul PolynomialBound.identity).add (PolynomialBound.constant 20)))

theorem countCost_polynomial : PolynomialBound countCost :=
  (gammaCost_polynomial.add ((PolynomialBound.constant 3).mul PolynomialBound.identity)).add
    (PolynomialBound.constant 4)

theorem literalCost_polynomial : PolynomialBound literalCost :=
  (gammaCost_polynomial.add ((PolynomialBound.constant 10).mul PolynomialBound.identity)).add
    (PolynomialBound.constant 23)

theorem clauseCost_polynomial : PolynomialBound clauseCost :=
  (((PolynomialBound.identity.mul (literalCost_polynomial.add (PolynomialBound.constant 1))).add
    countCost_polynomial).add PolynomialBound.identity).add (PolynomialBound.constant 6)

theorem bodyCost_polynomial : PolynomialBound bodyCost :=
  (countCost_polynomial.add (PolynomialBound.identity.mul (clauseCost_polynomial.add (PolynomialBound.constant 1)))).add
    (PolynomialBound.constant 4)

theorem completeCost_polynomial : PolynomialBound completeCost :=
  (((PolynomialBound.constant 9).mul PolynomialBound.identity).add (PolynomialBound.constant 14)).add
    ((((PolynomialBound.constant 7).mul PolynomialBound.identity).add (PolynomialBound.constant 74)).add bodyCost_polynomial)

def stackMachine : StackMachine.Machine := StackProgram.compile complete completeEncoding

theorem stackMachine_runs (word : Word) :
    ∃ time b out, time≤completeCost word.length ∧ StackMachine.runInput stackMachine time word=some (b,out) ∧
      Realizes (expected word) b out := by
  obtain ⟨time,b,out,ht,he,hs⟩:=complete_runs word
  exact ⟨time,b,out,ht,StackProgram.compile_exec completeEncoding he,hs⟩

def machine : Machine := StackCompile.compile stackMachine

/-- Total polynomial runtime on all raw binary words, including invalid pair
encodings, invalid CNS headers, oversized gamma fields and missing data. -/
theorem machine_polynomialTime : PolynomialTimeMachine machine :=
  StackCompile.polynomialTimeMachine_of_stack stackMachine completeCost completeCost_polynomial
    (fun word=>by obtain ⟨time,b,out,ht,he,_⟩:=stackMachine_runs word; exact ⟨time,b,out,ht,he⟩)

theorem machine_accepts_expected (word : Word) :
    Accepts machine word ↔ ∃ out, expected word=some out := by
  obtain ⟨time,b,out,_,hr,hs⟩:=stackMachine_runs word
  have ha:=StackCompile.accepts_iff stackMachine word ⟨time,b,out,hr⟩
  constructor
  · intro hacc
    obtain ⟨fuel,other,ho⟩:=ha.mp hacc
    have he:=StackMachine.run_deterministic stackMachine (StackMachine.initial stackMachine word) hr ho
    have hb : b=true:=congrArg Prod.fst he
    exact ⟨out,hs.success hb⟩
  · rintro ⟨q,hq⟩
    have hb : b=true := by
      unfold Realizes at hs
      rw [hq] at hs
      exact hs.1
    apply ha.mpr
    subst b
    exact ⟨time,out,hr⟩

end ConvexUnfolding.CNSVerifier.Full
