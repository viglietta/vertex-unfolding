module

public import ConvexUnfolding.Machines.Tokens

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Total unary-CNF parser/serializer loops with explicit primitive instruction
bounds, including every malformed-input path.
-/

@[expose] public section
namespace ConvexUnfolding.MachineCounting.Serializer

open Complexity Complexity.StackProgram Complexity.StackWords Complexity.StackParse
open Complexity.StackMachine (Registers set branch)

structure Bounded (bound : Nat) (r : Store) : Prop where
  clean : Clean r
  input_le : (r input).length≤bound
  outer_le : (r outer).length≤bound
  inner_le : (r inner).length≤bound
  maximum_le : (r maximum).length≤bound
  maximum_unary : r maximum=List.replicate (r maximum).length true

theorem Clean.counter {r : Store} (h : Clean r) (j : Reg)
    (hj : j=outer ∨ j=inner) (xs : Word) : Clean (set r j xs) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  rcases hj with rfl|rfl <;> constructor <;> simp_all

theorem Bounded.counter {B : Nat} {r : Store} (h : Bounded B r) (j : Reg)
    (hj : j=outer ∨ j=inner) (xs : Word) (hxs : xs.length≤B) : Bounded B (set r j xs) := by
  refine ⟨h.clean.counter j hj xs,?_,?_,?_,?_,?_⟩
  · rcases hj with rfl|rfl <;> simpa using h.input_le
  · rcases hj with rfl|rfl
    · simpa using hxs
    · simpa using h.outer_le
  · rcases hj with rfl|rfl
    · simpa using h.inner_le
    · simpa using hxs
  · rcases hj with rfl|rfl <;> simpa using h.maximum_le
  · rcases hj with rfl|rfl <;> simpa using h.maximum_unary

theorem Clean.countResult {r : Store} (h : Clean r) (j : Reg)
    (hj : j=outer ∨ j=inner) (n : Nat) (rest : Word) : Clean (countResult j r n rest) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  rcases hj with rfl|rfl <;> constructor <;> simp_all [Serializer.countResult]

theorem Bounded.countResult {B : Nat} {r : Store} (h : Bounded B r) (j : Reg)
    (hj : j=outer ∨ j=inner) (n : Nat) (rest : Word)
    (hp : SAT.readNat (r input)=some (n,rest)) : Bounded B (countResult j r n rest) := by
  have hlen := congrArg List.length (SAT.readNat_eq_some hp)
  simp only [List.length_append,SATBounds.writeNat_length] at hlen
  have hn : n≤B := by have hi:=h.input_le; omega
  have hr : rest.length≤B := by have hi:=h.input_le; omega
  refine ⟨h.clean.countResult j hj n rest,?_,?_,?_,?_,?_⟩
  · rcases hj with rfl|rfl <;> simpa [Serializer.countResult] using hr
  · rcases hj with rfl|rfl
    · simpa [Serializer.countResult] using hn
    · simpa [Serializer.countResult] using h.outer_le
  · rcases hj with rfl|rfl
    · simpa [Serializer.countResult] using h.inner_le
    · simpa [Serializer.countResult] using hn
  · rcases hj with rfl|rfl <;> simpa [Serializer.countResult] using h.maximum_le
  · rcases hj with rfl|rfl <;> simpa [Serializer.countResult] using h.maximum_unary

theorem Clean.literalResult {r : Store} (h : Clean r) (l : SAT.Literal) (rest : Word) :
    Clean (literalResult r l rest) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  constructor <;> simp_all [Serializer.literalResult]

theorem Bounded.literalResult {B : Nat} {r : Store} (h : Bounded B r) (l : SAT.Literal)
    (rest : Word) (hp : SAT.readLiteral (r input)=some (l,rest)) : Bounded B (literalResult r l rest) := by
  have hlen := congrArg List.length (SAT.readLiteral_eq_some hp)
  simp only [List.length_append,SATBounds.encodeLiteral_length] at hlen
  have hn : l.var+1≤B := by have hi:=h.input_le; omega
  have hr : rest.length≤B := by have hi:=h.input_le; omega
  refine ⟨h.clean.literalResult l rest,?_,?_,?_,?_,?_⟩
  · simpa [Serializer.literalResult] using hr
  · simpa [Serializer.literalResult] using h.outer_le
  · simpa [Serializer.literalResult] using h.inner_le
  · simpa [Serializer.literalResult] using Nat.max_le.mpr ⟨hn,h.maximum_le⟩
  · simp [Serializer.literalResult]

def Realizes (expected : Option Store) (b : Bool) (out : Store) : Prop :=
  match expected with
  | none => b=false
  | some r => b=true ∧ out=r

def iterations (j : Reg) (process : Store → Option Store) : Nat → Store → Option Store
  | 0,r => some r
  | n+1,r => do
      let middle ← process (set r j (List.replicate n true))
      iterations j process n middle

theorem iterations_runs {L : Type} (body : Program 10 L) (j : Reg)
    (process : Store → Option Store) (I : Store → Prop) (cost : Nat)
    (hpop : ∀ r tail, I r → r j=true::tail → I (set r j tail))
    (hbody : ∀ r, I r → ∃ time b out, time≤cost ∧ Exec body body.start r time (b,out) ∧
      Realizes (process r) b out ∧ (b=true → I out ∧ out j=r j))
    (n : Nat) (r : Store) (hn : r j=List.replicate n true) (hI : I r) :
    ∃ time b out, time≤n*(cost+1)+2 ∧
      Exec (whileCounter j body) (.inl false) r time (b,out) ∧
      Realizes (iterations j process n r) b out ∧ (b=true → I out ∧ out j=[]) := by
  induction n generalizing r with
  | zero =>
    refine ⟨2,true,r,by simp,exec_whileCounter_done j body r (by simpa using hn),?_,?_⟩
    · simp [Realizes,iterations]
    · intro _; exact ⟨hI,by simpa using hn⟩
  | succ n ih =>
    let r₁ := set r j (List.replicate n true)
    have hcons : r j=true::List.replicate n true := by simpa [List.replicate_succ] using hn
    have hI₁ : I r₁ := hpop r _ hI hcons
    obtain ⟨time,b,mid,ht,he,hsem,hgood⟩ := hbody r₁ hI₁
    cases hp : process r₁ with
    | none =>
      have hb : b=false := by simpa [Realizes,hp] using hsem
      subst b
      refine ⟨time+1,false,mid,?_,exec_whileCounter_failure j body hcons he,?_,by simp⟩
      · have hh : cost+1≤(n+1)*(cost+1) := by simp [Nat.succ_mul]
        omega
      · simpa [iterations,r₁,Realizes,hp]
    | some middle =>
      have hmid : b=true ∧ mid=middle := by simpa [Realizes,hp] using hsem
      obtain ⟨rfl,rfl⟩ := hmid
      obtain ⟨hIm,hmj⟩ := hgood rfl
      have hnm : mid j=List.replicate n true := by simpa [r₁] using hmj
      obtain ⟨s,b,out,hs,her,hrsem,hrgood⟩ := ih mid hnm hIm
      refine ⟨time+s+1,b,out,?_,exec_whileCounter_next j body hcons he her,?_,hrgood⟩
      · simp only [Nat.succ_mul]; omega
      · simpa [iterations,r₁,hp] using hrsem

def literalStep (r : Store) : Option Store := do
  let (l,rest) ← SAT.readLiteral (r input)
  pure (literalResult r l rest)

theorem literal_runs (B : Nat) (r : Store) (h : Bounded B r) :
    ∃ time b out, time≤45*B+80 ∧ Exec literal literal.start r time (b,out) ∧
      Realizes (literalStep r) b out ∧
      (b=true → Bounded B out ∧ out outer=r outer ∧ out inner=r inner) := by
  cases hp : SAT.readLiteral (r input) with
  | none =>
    obtain ⟨time,out,ht,he⟩ := literal_failure r h.clean hp
    refine ⟨time,false,out,by have hi:=h.input_le; omega,he,?_,by simp⟩
    simp [literalStep,hp,Realizes]
  | some pair =>
    obtain ⟨l,rest⟩ := pair
    obtain ⟨time,ht,he⟩ := literal_success l rest r h.clean h.maximum_unary hp
    have hlen := congrArg List.length (SAT.readLiteral_eq_some hp)
    simp only [List.length_append,SATBounds.encodeLiteral_length] at hlen
    refine ⟨time,true,literalResult r l rest,?_,he,?_,?_⟩
    · have hi:=h.input_le; have hm:=h.maximum_le; omega
    · simp [literalStep,hp,Realizes]
    · intro _
      exact ⟨h.literalResult l rest hp,by simp [literalResult],by simp [literalResult]⟩

def literalsStep := iterations inner literalStep

theorem literals_runs (B n : Nat) (r : Store) (h : Bounded B r)
    (hn : r inner=List.replicate n true) :
    ∃ time b out, time≤n*(45*B+81)+2 ∧
      Exec (whileCounter inner literal) (.inl false) r time (b,out) ∧
      Realizes (literalsStep n r) b out ∧
      (b=true → Bounded B out ∧ out outer=r outer ∧ out inner=[]) := by
  let I := fun q : Store => Bounded B q ∧ q outer=r outer
  have hpop : ∀ q tail, I q → q inner=true::tail → I (set q inner tail) := by
    intro q tail hq ht
    have hlen : tail.length≤B := by have hh:=hq.1.inner_le; simp only [ht,List.length_cons] at hh; omega
    exact ⟨hq.1.counter inner (Or.inr rfl) tail hlen,by simpa using hq.2⟩
  have hbody : ∀ q, I q → ∃ time b out, time≤45*B+80 ∧ Exec literal literal.start q time (b,out) ∧
      Realizes (literalStep q) b out ∧ (b=true → I out ∧ out inner=q inner) := by
    intro q hq
    obtain ⟨time,b,out,ht,he,hs,hg⟩ := literal_runs B q hq.1
    refine ⟨time,b,out,ht,he,hs,?_⟩
    intro hb
    obtain ⟨hbo,hoo,hio⟩ := hg hb
    exact ⟨⟨hbo,hoo.trans hq.2⟩,hio⟩
  obtain ⟨time,b,out,ht,he,hs,hg⟩ := iterations_runs literal inner literalStep I (45*B+80)
    hpop hbody n r hn ⟨h,rfl⟩
  refine ⟨time,b,out,by simpa [Nat.add_assoc] using ht,he,hs,?_⟩
  intro hb
  obtain ⟨⟨hbo,hoo⟩,hio⟩ := hg hb
  exact ⟨hbo,hoo,hio⟩

abbrev ClauseLabel := Sum CountLabel (Sum Bool LiteralLabel)
def clause : Program 10 ClauseLabel := seq (readCount inner) (whileCounter inner literal)
def clauseEncoding : Encoding ClauseLabel := readCountEncoding.sum (Encoding.bool.sum literalEncoding)

def clauseStep (r : Store) : Option Store := do
  let (n,rest) ← SAT.readNat (r input)
  literalsStep n (countResult inner r n rest)

def clauseBudget (B : Nat) := B*(45*B+81)+32*B+43

theorem clause_runs (B : Nat) (r : Store) (h : Bounded B r) :
    ∃ time b out, time≤clauseBudget B ∧ Exec clause clause.start r time (b,out) ∧
      Realizes (clauseStep r) b out ∧
      (b=true → Bounded B out ∧ out outer=r outer ∧ out inner=[]) := by
  cases hp : SAT.readNat (r input) with
  | none =>
    obtain ⟨out,he⟩ := readCount_failure inner r h.clean hp
    have hf := exec_seq_failure (readCount inner) (whileCounter inner literal) he
    refine ⟨2*(r input).length+4,false,out,?_,hf,?_,by simp⟩
    · have hi:=h.input_le; unfold clauseBudget; omega
    · simp [clauseStep,hp,Realizes]
  | some pair =>
    obtain ⟨n,rest⟩ := pair
    let r₁ := countResult inner r n rest
    obtain ⟨tr,htr,her⟩ := readCount_success inner (Or.inr rfl) n rest r h.clean hp
    have hb₁ : Bounded B r₁ := h.countResult inner (Or.inr rfl) n rest hp
    have hn₁ : r₁ inner=List.replicate n true := by simp [r₁,countResult]
    obtain ⟨time,b,out,ht,he,hs,hg⟩ := literals_runs B n r₁ hb₁ hn₁
    have hall := exec_seq (readCount inner) (whileCounter inner literal) her he
    refine ⟨tr+time,b,out,?_,hall,?_,?_⟩
    · have hlen := congrArg List.length (SAT.readNat_eq_some hp)
      simp only [List.length_append,SATBounds.writeNat_length] at hlen
      have hn : n≤B := by have hi:=h.input_le; omega
      have hmul := Nat.mul_le_mul_right (45*B+81) hn
      have hi:=h.inner_le
      unfold clauseBudget
      omega
    · simpa [clauseStep,hp,r₁] using hs
    · intro hb
      obtain ⟨hbo,hoo,hio⟩ := hg hb
      exact ⟨hbo,by simpa [r₁,countResult] using hoo,hio⟩

def clausesStep := iterations outer clauseStep

theorem clauses_runs (B n : Nat) (r : Store) (h : Bounded B r)
    (hn : r outer=List.replicate n true) :
    ∃ time b out, time≤n*(clauseBudget B+1)+2 ∧
      Exec (whileCounter outer clause) (.inl false) r time (b,out) ∧
      Realizes (clausesStep n r) b out ∧ (b=true → Bounded B out ∧ out outer=[]) := by
  have hpop : ∀ q tail, Bounded B q → q outer=true::tail → Bounded B (set q outer tail) := by
    intro q tail hq ht
    have hlen : tail.length≤B := by have hh:=hq.outer_le; simp only [ht,List.length_cons] at hh; omega
    exact hq.counter outer (Or.inl rfl) tail hlen
  have hbody : ∀ q, Bounded B q → ∃ time b out, time≤clauseBudget B ∧
      Exec clause clause.start q time (b,out) ∧ Realizes (clauseStep q) b out ∧
      (b=true → Bounded B out ∧ out outer=q outer) := by
    intro q hq
    obtain ⟨time,b,out,ht,he,hs,hg⟩ := clause_runs B q hq
    refine ⟨time,b,out,ht,he,hs,?_⟩
    intro hb
    exact ⟨(hg hb).1,(hg hb).2.1⟩
  exact iterations_runs clause outer clauseStep (Bounded B) (clauseBudget B) hpop hbody n r hn h

def testEmpty : Program 10 (Fin 3) where
  start := 0
  code q := if q=0 then .peek input 1 2 2 else if q=1 then .halt true else .halt false

theorem testEmpty_exec (r : Store) : Exec testEmpty 0 r 2 ((r input).isEmpty,r) := by
  cases hi : r input with
  | nil =>
    exact Exec.next (q':=1) (r':=r) (by simp [StackProgram.step,testEmpty,hi,branch])
      (.halt (by simp [StackProgram.step,testEmpty,hi]))
  | cons b tail =>
    exact Exec.next (q':=2) (r':=r) (by cases b <;> simp [StackProgram.step,testEmpty,hi,branch])
      (.halt (by simp [StackProgram.step,testEmpty,hi]))

abbrev ParseLabel := Sum CountLabel (Sum (Sum Bool ClauseLabel) (Fin 3))
def parseCNF : Program 10 ParseLabel := seq (readCount outer) (seq (whileCounter outer clause) testEmpty)
def parseEncoding : Encoding ParseLabel := readCountEncoding.sum ((Encoding.bool.sum clauseEncoding).sum (Encoding.fin 2))

def parseStep (r : Store) : Option Store := do
  let (n,rest) ← SAT.readNat (r input)
  let out ← clausesStep n (countResult outer r n rest)
  if (out input).isEmpty then some out else none

def parseBudget (B : Nat) := B*(clauseBudget B+1)+32*B+45

theorem parseCNF_runs (B : Nat) (r : Store) (h : Bounded B r) :
    ∃ time b out, time≤parseBudget B ∧ Exec parseCNF parseCNF.start r time (b,out) ∧
      Realizes (parseStep r) b out ∧ (b=true → Bounded B out ∧ out input=[]) := by
  cases hp : SAT.readNat (r input) with
  | none =>
    obtain ⟨out,he⟩ := readCount_failure outer r h.clean hp
    have hf := exec_seq_failure (readCount outer) (seq (whileCounter outer clause) testEmpty) he
    refine ⟨2*(r input).length+4,false,out,?_,hf,?_,by simp⟩
    · have hi:=h.input_le; unfold parseBudget; omega
    · simp [parseStep,hp,Realizes]
  | some pair =>
    obtain ⟨n,rest⟩ := pair
    let r₁ := countResult outer r n rest
    obtain ⟨tr,htr,her⟩ := readCount_success outer (Or.inl rfl) n rest r h.clean hp
    have hb₁ : Bounded B r₁ := h.countResult outer (Or.inl rfl) n rest hp
    have hn₁ : r₁ outer=List.replicate n true := by simp [r₁,countResult]
    obtain ⟨time,b,mid,ht,he,hs,hg⟩ := clauses_runs B n r₁ hb₁ hn₁
    have hlen := congrArg List.length (SAT.readNat_eq_some hp)
    simp only [List.length_append,SATBounds.writeNat_length] at hlen
    have hn : n≤B := by have hi:=h.input_le; omega
    have hmul := Nat.mul_le_mul_right (clauseBudget B+1) hn
    cases hout : clausesStep n r₁ with
    | none =>
      have hb : b=false := by simpa [Realizes,hout] using hs
      subst b
      have hf := exec_seq_failure (whileCounter outer clause) testEmpty he
      have hall := exec_seq (readCount outer) (seq (whileCounter outer clause) testEmpty) her hf
      refine ⟨tr+time,false,mid,?_,hall,?_,by simp⟩
      · have ho:=h.outer_le; unfold parseBudget; omega
      · simp only [parseStep,hp,Option.bind_some]
        change Realizes ((clausesStep n r₁).bind _) false mid
        rw [hout]
        rfl
    | some q =>
      have hmid : b=true ∧ mid=q := by simpa [Realizes,hout] using hs
      obtain ⟨rfl,rfl⟩ := hmid
      have hend := testEmpty_exec mid
      have hall := exec_seq (readCount outer) (seq (whileCounter outer clause) testEmpty)
        her (exec_seq (whileCounter outer clause) testEmpty he hend)
      refine ⟨tr+(time+2),(mid input).isEmpty,mid,?_,hall,?_,?_⟩
      · have ho:=h.outer_le; unfold parseBudget; omega
      · simp only [parseStep,hp,Option.bind_some]
        change Realizes ((clausesStep n r₁).bind _) (mid input).isEmpty mid
        rw [hout]
        cases hz : (mid input).isEmpty <;>
          simp only [Option.bind_some,hz,Bool.false_eq_true,ite_false,ite_true,Realizes] <;> simp
      · intro hb
        exact ⟨(hg rfl).1,List.isEmpty_iff.mp hb⟩

end ConvexUnfolding.MachineCounting.Serializer
