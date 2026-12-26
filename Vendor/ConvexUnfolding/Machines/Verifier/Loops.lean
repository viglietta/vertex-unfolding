module

public import ConvexUnfolding.Machines.Verifier.Invariants

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Total counted clause and formula loops for the actual CNS verifier.
-/

@[expose] public section
namespace ConvexUnfolding.CNSVerifier.Full

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set branch)

theorem Realizes.success {expected : Option Store} {b : Bool} {out : Store}
    (h : Realizes expected b out) (hb : b=true) : expected=some out := by
  cases expected with
  | none => simp [Realizes,hb] at h
  | some q =>
    have he : out=q := h.2
    rw [he]

def iterations (j : Reg) (process : Store → Option Store) : Nat → Store → Option Store
  | 0,r => some r
  | n+1,r => do
      let mid ← process (set r j (unary n))
      iterations j process n mid

theorem iterations_runs {L : Type} (body : Program 12 L) (j : Reg)
    (process : Store → Option Store) (I : Store → Prop) (cost : Nat)
    (hpop : ∀ r tail, I r → r j=true::tail → I (set r j tail))
    (hbody : ∀ r, I r → ∃ time b out, time≤cost ∧ Exec body body.start r time (b,out) ∧
      Realizes (process r) b out ∧ (b=true → I out ∧ out j=r j))
    (n : Nat) (r : Store) (hn : r j=unary n) (hI : I r) :
    ∃ time b out, time≤n*(cost+1)+2 ∧
      Exec (whileCounter j body) (.inl false) r time (b,out) ∧
      Realizes (iterations j process n r) b out ∧ (b=true → I out ∧ out j=[]) := by
  induction n generalizing r with
  | zero =>
    refine ⟨2,true,r,by simp,exec_whileCounter_done j body r (by simpa using hn),?_,?_⟩
    · simp [Realizes,iterations]
    · intro _; exact ⟨hI,by simpa using hn⟩
  | succ n ih =>
    let r₁:=set r j (unary n)
    have hcons : r j=true::unary n := by simpa [unary,List.replicate_succ] using hn
    have hI₁ : I r₁:=hpop r _ hI hcons
    obtain ⟨time,b,mid,ht,he,hs,hg⟩:=hbody r₁ hI₁
    cases hp : process r₁ with
    | none =>
      have hb : b=false := by simpa [Realizes,hp] using hs
      subst b
      refine ⟨time+1,false,mid,?_,exec_whileCounter_failure j body hcons he,?_,by simp⟩
      · have hh : cost+1≤(n+1)*(cost+1) := by simp [Nat.succ_mul]
        omega
      · simp [iterations,r₁,Realizes,hp]
    | some q =>
      have hmid : b=true ∧ mid=q := by simpa [Realizes,hp] using hs
      obtain ⟨rfl,rfl⟩:=hmid
      obtain ⟨hIm,hmj⟩:=hg rfl
      have hnm : mid j=unary n := by simpa [r₁] using hmj
      obtain ⟨s,b,out,hs,her,hrsem,hrgood⟩:=ih mid hnm hIm
      refine ⟨time+s+1,b,out,?_,exec_whileCounter_next j body hcons he her,?_,hrgood⟩
      · simp only [Nat.succ_mul]; omega
      · simpa [iterations,r₁,hp] using hrsem

def literalSteps (B : Nat) := iterations inner (literalStep B)

theorem literals_runs (B n : Nat) (r : Store) (h : Bounded B r) (hn : r inner=unary n) :
    ∃ time b out, time≤n*(literalCost B+1)+2 ∧
      Exec (whileCounter inner literal) (.inl false) r time (b,out) ∧
      Realizes (literalSteps B n r) b out ∧
      (b=true → Bounded B out ∧ out certificate=r certificate ∧ out outer=r outer ∧ out inner=[]) := by
  let I:=fun q : Store=>Bounded B q ∧ q certificate=r certificate ∧ q outer=r outer
  have hpop : ∀ q tail, I q → q inner=true::tail → I (set q inner tail) := by
    intro q tail hq ht
    have hlen : tail.length≤B := by have hh:=hq.1.inner_le; simp only [ht,List.length_cons] at hh; omega
    exact ⟨hq.1.counter inner (Or.inr rfl) tail hlen,by simpa using hq.2.1,by simpa using hq.2.2⟩
  have hbody : ∀ q, I q → ∃ time b out, time≤literalCost B ∧ Exec literal literal.start q time (b,out) ∧
      Realizes (literalStep B q) b out ∧ (b=true → I out ∧ out inner=q inner) := by
    intro q hq
    obtain ⟨time,b,out,ht,he,hs⟩:=literal_runs B q hq.1
    refine ⟨time,b,out,ht,he,hs,?_⟩
    intro hb
    obtain ⟨hbo,hco,hoo,hio⟩:=literalStep_good B q out hq.1 (hs.success hb)
    exact ⟨⟨hbo,hco.trans hq.2.1,hoo.trans hq.2.2⟩,hio⟩
  obtain ⟨time,b,out,ht,he,hs,hg⟩:=iterations_runs literal inner (literalStep B) I (literalCost B)
    hpop hbody n r hn ⟨h,rfl,rfl⟩
  refine ⟨time,b,out,ht,he,hs,?_⟩
  intro hb
  obtain ⟨⟨hbo,hco,hoo⟩,hio⟩:=hg hb
  exact ⟨hbo,hco,hoo,hio⟩

def testRegister (j : Reg) (emptyResult nonemptyResult : Bool) : Program 12 (Fin 3) where
  start := 0
  code q := if q=0 then .peek j 1 2 2 else if q=1 then .halt emptyResult else .halt nonemptyResult

theorem testRegister_exec (j : Reg) (emptyResult nonemptyResult : Bool) (r : Store) :
    Exec (testRegister j emptyResult nonemptyResult) 0 r 2
      ((if (r j).isEmpty then emptyResult else nonemptyResult),r) := by
  cases hr : r j with
  | nil =>
    exact Exec.next (q':=1) (r':=r) (by simp [StackProgram.step,testRegister,hr,branch])
      (.halt (by simp [StackProgram.step,testRegister,hr]))
  | cons b tail =>
    exact Exec.next (q':=2) (r':=r) (by cases b <;> simp [StackProgram.step,testRegister,hr,branch])
      (.halt (by simp [StackProgram.step,testRegister,hr]))

abbrev ClauseLabel := Sum Bool (Sum CountLabel (Sum (Sum Bool LiteralLabel) (Fin 3)))
def clause : Program 12 ClauseLabel :=
  seq (clear flag) (seq (readCount inner) (seq (whileCounter inner literal) (testRegister flag false true)))
def clauseEncoding : Encoding ClauseLabel :=
  Encoding.bool.sum (countEncoding.sum ((Encoding.bool.sum literalEncoding).sum (Encoding.fin 2)))

def clauseStep (B : Nat) (r : Store) : Option Store := do
  let (n,tail) ← decodeBounded B (r source)
  let out ← literalSteps B n (countFinish B inner (set r flag []) n tail)
  if (out flag).isEmpty then none else some out

def clauseCost (B : Nat) := B*(literalCost B+1)+countCost B+B+6

theorem clause_runs (B : Nat) (r : Store) (h : Bounded B r) :
    ∃ time b out, time≤clauseCost B ∧ Exec clause clause.start r time (b,out) ∧
      Realizes (clauseStep B r) b out ∧
      (b=true → Bounded B out ∧ out certificate=r certificate ∧ out outer=r outer) := by
  let r₀:=set r flag []
  have hclear:=exec_clear flag r
  have h₀ : Bounded B r₀:=h.clear_flag
  obtain ⟨tc,b,mid,htc,hec,hsc⟩:=readCount_runs B inner (Or.inr rfl) r₀ h₀
  cases hp : decodeBounded B (r source) with
  | none =>
    have hb : b=false := by simpa [Realizes,countStep,r₀,hp] using hsc
    subst b
    have hfail:=exec_seq_failure (readCount inner) (seq (whileCounter inner literal) (testRegister flag false true)) hec
    have hall:=exec_seq (clear flag)
      (seq (readCount inner) (seq (whileCounter inner literal) (testRegister flag false true))) hclear hfail
    refine ⟨(r flag).length+2+tc,false,mid,?_,hall,by simp [clauseStep,hp,Realizes],by simp⟩
    have hf:=h.flag_le
    unfold clauseCost
    omega
  | some pair =>
    obtain ⟨n,tail⟩:=pair
    let r₁:=countFinish B inner r₀ n tail
    have hmid : b=true ∧ mid=r₁ := by simpa [Realizes,countStep,r₀,hp,r₁] using hsc
    obtain ⟨rfl,rfl⟩:=hmid
    have h₁ : Bounded B r₁ := h₀.countFinish inner (Or.inr rfl) n tail (by simpa [r₀] using hp)
    have hni : r₁ inner=unary n := by simp [r₁,countFinish]
    obtain ⟨tl,b,out,htl,hel,hsl,hgl⟩:=literals_runs B n r₁ h₁ hni
    have hnB: n≤B:=(decodeBounded_size B (r source) n tail hp).1
    have hmul:=Nat.mul_le_mul_right (literalCost B+1) hnB
    cases hs : literalSteps B n r₁ with
    | none =>
      have hb : b=false := by simpa [Realizes,hs] using hsl
      subst b
      have hfail:=exec_seq_failure (whileCounter inner literal) (testRegister flag false true) hel
      have hall:=exec_seq (clear flag)
        (seq (readCount inner) (seq (whileCounter inner literal) (testRegister flag false true))) hclear
        (exec_seq (readCount inner) (seq (whileCounter inner literal) (testRegister flag false true)) hec hfail)
      refine ⟨(r flag).length+2+(tc+tl),false,out,?_,hall,?_,by simp⟩
      · have hf:=h.flag_le; unfold clauseCost; omega
      · simp only [clauseStep,hp]
        change Realizes ((literalSteps B n r₁).bind _) false out
        rw [hs]
        rfl
    | some q =>
      have ho : b=true ∧ out=q := by simpa [Realizes,hs] using hsl
      obtain ⟨rfl,rfl⟩:=ho
      have htest:=testRegister_exec flag false true out
      have hall:=exec_seq (clear flag)
        (seq (readCount inner) (seq (whileCounter inner literal) (testRegister flag false true))) hclear
        (exec_seq (readCount inner) (seq (whileCounter inner literal) (testRegister flag false true)) hec
          (exec_seq (whileCounter inner literal) (testRegister flag false true) hel htest))
      refine ⟨(r flag).length+2+(tc+(tl+2)),(if (out flag).isEmpty then false else true),out,?_,hall,?_,?_⟩
      · have hf:=h.flag_le; unfold clauseCost; omega
      · simp only [clauseStep,hp]
        change Realizes ((literalSteps B n r₁).bind _) (if (out flag).isEmpty then false else true) out
        rw [hs]
        cases hh : (out flag).isEmpty <;>
          simp only [Option.bind_some,hh,Bool.false_eq_true,ite_false,ite_true,Realizes] <;> simp
      · intro _
        obtain ⟨hbo,hco,hoo,_⟩:=hgl rfl
        exact ⟨hbo,by simpa [r₁,countFinish,r₀] using hco,by simpa [r₁,countFinish,r₀] using hoo⟩

def clauseSteps (B : Nat) := iterations outer (clauseStep B)

theorem clauses_runs (B n : Nat) (r : Store) (h : Bounded B r) (hn : r outer=unary n) :
    ∃ time b out, time≤n*(clauseCost B+1)+2 ∧
      Exec (whileCounter outer clause) (.inl false) r time (b,out) ∧
      Realizes (clauseSteps B n r) b out ∧
      (b=true → Bounded B out ∧ out certificate=r certificate ∧ out outer=[]) := by
  let I:=fun q : Store=>Bounded B q ∧ q certificate=r certificate
  have hpop : ∀ q tail, I q → q outer=true::tail → I (set q outer tail) := by
    intro q tail hq ht
    have hlen : tail.length≤B := by have hh:=hq.1.outer_le; simp only [ht,List.length_cons] at hh; omega
    exact ⟨hq.1.counter outer (Or.inl rfl) tail hlen,by simpa using hq.2⟩
  have hbody : ∀ q, I q → ∃ time b out, time≤clauseCost B ∧ Exec clause clause.start q time (b,out) ∧
      Realizes (clauseStep B q) b out ∧ (b=true → I out ∧ out outer=q outer) := by
    intro q hq
    obtain ⟨time,b,out,ht,he,hs,hg⟩:=clause_runs B q hq.1
    refine ⟨time,b,out,ht,he,hs,?_⟩
    intro hb
    obtain ⟨hbo,hco,hoo⟩:=hg hb
    exact ⟨⟨hbo,hco.trans hq.2⟩,hoo⟩
  obtain ⟨time,b,out,ht,he,hs,hg⟩:=iterations_runs clause outer (clauseStep B) I (clauseCost B)
    hpop hbody n r hn ⟨h,rfl⟩
  refine ⟨time,b,out,ht,he,hs,?_⟩
  intro hb
  obtain ⟨⟨hbo,hco⟩,hoo⟩:=hg hb
  exact ⟨hbo,hco,hoo⟩

abbrev BodyLabel := Sum CountLabel (Sum (Sum Bool ClauseLabel) (Fin 3))
def body : Program 12 BodyLabel := seq (readCount outer) (seq (whileCounter outer clause) (testRegister source true false))
def bodyEncoding : Encoding BodyLabel := countEncoding.sum ((Encoding.bool.sum clauseEncoding).sum (Encoding.fin 2))

def bodyStep (B : Nat) (r : Store) : Option Store := do
  let (n,tail) ← decodeBounded B (r source)
  let out ← clauseSteps B n (countFinish B outer r n tail)
  if (out source).isEmpty then some out else none

def bodyCost (B : Nat) := countCost B+B*(clauseCost B+1)+4

theorem body_runs (B : Nat) (r : Store) (h : Bounded B r) :
    ∃ time b out, time≤bodyCost B ∧ Exec body body.start r time (b,out) ∧
      Realizes (bodyStep B r) b out ∧
      (b=true → Bounded B out ∧ out certificate=r certificate ∧ out source=[]) := by
  obtain ⟨tc,b,mid,htc,hec,hsc⟩:=readCount_runs B outer (Or.inl rfl) r h
  cases hp : decodeBounded B (r source) with
  | none =>
    have hb : b=false := by simpa [Realizes,countStep,hp] using hsc
    subst b
    have hall:=exec_seq_failure (readCount outer) (seq (whileCounter outer clause) (testRegister source true false)) hec
    exact ⟨tc,false,mid,by unfold bodyCost; omega,hall,by simp [bodyStep,hp,Realizes],by simp⟩
  | some pair =>
    obtain ⟨n,tail⟩:=pair
    let r₁:=countFinish B outer r n tail
    have hmid : b=true ∧ mid=r₁ := by simpa [Realizes,countStep,hp,r₁] using hsc
    obtain ⟨rfl,rfl⟩:=hmid
    have h₁ : Bounded B r₁:=h.countFinish outer (Or.inl rfl) n tail hp
    have hno : r₁ outer=unary n := by simp [r₁,countFinish]
    obtain ⟨tl,b,out,htl,hel,hsl,hgl⟩:=clauses_runs B n r₁ h₁ hno
    have hnB: n≤B:=(decodeBounded_size B (r source) n tail hp).1
    have hmul:=Nat.mul_le_mul_right (clauseCost B+1) hnB
    cases hs : clauseSteps B n r₁ with
    | none =>
      have hb : b=false := by simpa [Realizes,hs] using hsl
      subst b
      have hfail:=exec_seq_failure (whileCounter outer clause) (testRegister source true false) hel
      have hall:=exec_seq (readCount outer) (seq (whileCounter outer clause) (testRegister source true false)) hec hfail
      refine ⟨tc+tl,false,out,by unfold bodyCost; omega,hall,?_,by simp⟩
      simp only [bodyStep,hp]
      change Realizes ((clauseSteps B n r₁).bind _) false out
      rw [hs]
      rfl
    | some q =>
      have ho : b=true ∧ out=q := by simpa [Realizes,hs] using hsl
      obtain ⟨rfl,rfl⟩:=ho
      have htest:=testRegister_exec source true false out
      have hall:=exec_seq (readCount outer) (seq (whileCounter outer clause) (testRegister source true false)) hec
        (exec_seq (whileCounter outer clause) (testRegister source true false) hel htest)
      refine ⟨tc+(tl+2),(if (out source).isEmpty then true else false),out,by unfold bodyCost; omega,hall,?_,?_⟩
      · simp only [bodyStep,hp]
        change Realizes ((clauseSteps B n r₁).bind _) (if (out source).isEmpty then true else false) out
        rw [hs]
        cases hh : (out source).isEmpty <;>
          simp only [Option.bind_some,hh,Bool.false_eq_true,ite_false,ite_true,Realizes] <;> simp
      · intro hb
        have he : (out source).isEmpty=true := by
          cases hh : (out source).isEmpty <;> simp [hh] at hb ⊢
        obtain ⟨hbo,hco,_⟩:=hgl rfl
        exact ⟨hbo,by simpa [r₁,countFinish] using hco,List.isEmpty_iff.mp he⟩

end ConvexUnfolding.CNSVerifier.Full
