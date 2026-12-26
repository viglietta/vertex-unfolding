module

public import ConvexUnfolding.Machines.Maximum
public import Complexity.StackParse

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

The literal total encoding conversion and its finite-control token programs.
-/

@[expose] public section
namespace ConvexUnfolding.MachineCounting.Serializer

open Complexity Complexity.StackProgram Complexity.StackWords Complexity.StackParse
open Complexity.StackMachine (Registers set branch)
open ConvexUnfolding.BinarySource (binaryTail encodeNat)

/-- Total conversion, with a fixed malformed output and the exact occurring
variable bound. On the registered emitter this bound equals its full rectangle. -/
def unaryToCNS (w : Word) : Word :=
  match SAT.decode w with
  | none => []
  | some f => BinarySource.encode ⟨SAT.variableBound f,f⟩

theorem binaryTail_length_le (n : Nat) : (binaryTail n).length ≤ n-1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n≤1
    · simp [binaryTail,h]
    · have hn : 0<n := by omega
      have hd : n/2<n := Nat.div_lt_self hn (by decide)
      have hh := ih (n/2) hd
      rw [binaryTail,ite_eq_right h,List.length_append]
      simp only [List.length_cons,List.length_nil]
      omega

theorem encodeNat_length_le (n : Nat) : (encodeNat n).length ≤ 2*n+1 := by
  have hh := binaryTail_length_le (n+1)
  simp only [encodeNat,List.length_append,List.length_replicate,List.length_cons]
  omega

structure Clean (r : Store) : Prop where
  number_nil : r number = []
  quotient_nil : r quotient = []
  zeros_nil : r zeros = []
  token_nil : r token = []
  work_nil : r work = []
  scratch_nil : r scratch = []

abbrev EmitNumberLabel := Sum (Sum Bool (Fin 15)) (Fin 4)
def emitNumber : Program 10 EmitNumberLabel := seq gamma (transfer token output)
def emitNumberEncoding : Encoding EmitNumberLabel := gammaEncoding.sum (Encoding.fin 3)

theorem emitNumber_exec (n : Nat) (r : Store) (hn : r number = List.replicate n true)
    (hq : r quotient = []) (hz : r zeros = []) (htok : r token = []) :
    ∃ time, time ≤ 24*n+31 ∧ Exec emitNumber emitNumber.start r time
      (true,set (set r number []) output ((encodeNat n).reverse++r output)) := by
  change r 5 = [] at hq
  change r 6 = [] at hz
  change r 7 = [] at htok
  let r₁ := set (set r number []) token (encodeNat n++r token)
  obtain ⟨time,ht,he⟩ := gamma_exec n r hn hq hz
  have htr := exec_transfer token output (by decide) r₁
  have hout : set (set r₁ token []) output ((r₁ token).reverse++r₁ output) =
      set (set r number []) output ((encodeNat n).reverse++r output) := by
    funext a
    by_cases ho : a = output
    · subst a; simp [r₁,htok]
    · by_cases htok' : a = token
      · subst a; simp [r₁,htok]
      · simp [r₁,StackMachine.set,ho,htok']
  rw [hout] at htr
  have hall := exec_seq gamma (transfer token output) he htr
  refine ⟨time+(2*(r₁ token).length+2),?_,hall⟩
  have hl := encodeNat_length_le n
  simp only [r₁,StackMachine.set_same,htok,List.append_nil]
  omega

abbrev CountLabel := Sum (Sum Bool (Fin 4))
  (Sum (Sum Bool (Sum (Fin 4) (Fin 6))) EmitNumberLabel)
def readCount (counter : Reg) : Program 10 CountLabel :=
  seq (readUnary input number) (seq (copy number counter scratch) emitNumber)
def readCountEncoding : Encoding CountLabel :=
  readUnaryEncoding.sum (copyMapEncoding.sum emitNumberEncoding)

def countResult (counter : Reg) (r : Store) (n : Nat) (rest : Word) : Store :=
  set (set (set (set r input rest) number []) counter (List.replicate n true)) output
    ((encodeNat n).reverse++r output)

theorem readCount_success (counter : Reg) (hc : counter=outer ∨ counter=inner)
    (n : Nat) (rest : Word) (r : Store) (hclean : Clean r)
    (hp : SAT.readNat (r input)=some (n,rest)) :
    ∃ time, time ≤ (r counter).length+31*n+41 ∧
      Exec (readCount counter) (readCount counter).start r time
        (true,countResult counter r n rest) := by
  let r₁ := set (set r input rest) number (List.replicate n true)
  let r₂ := set r₁ counter (r₁ number)
  have hread := exec_readUnary_encoded input number (by decide) n rest r (SAT.readNat_eq_some hp)
  have hn : number≠counter := by rcases hc with rfl|rfl <;> decide
  have hs : counter≠scratch := by rcases hc with rfl|rfl <;> decide
  have hcopy := exec_copy number counter scratch hn (by decide) hs r₁
    (by simpa [r₁] using hclean.scratch_nil)
  have hnum : r₂ number = List.replicate n true := by simp [r₂,r₁,hn]
  have hq : r₂ quotient=[] := by rcases hc with rfl|rfl <;> simpa [r₂,r₁] using hclean.quotient_nil
  have hz : r₂ zeros=[] := by rcases hc with rfl|rfl <;> simpa [r₂,r₁] using hclean.zeros_nil
  have ht : r₂ token=[] := by rcases hc with rfl|rfl <;> simpa [r₂,r₁] using hclean.token_nil
  obtain ⟨time,htime,he⟩ := emitNumber_exec n r₂ hnum hq hz ht
  have hout : set (set r₂ number []) output ((encodeNat n).reverse++r₂ output) =
      countResult counter r n rest := by
    funext a
    by_cases ho : a=output
    · subst a; rcases hc with rfl|rfl <;> simp [countResult,r₂,r₁]
    · by_cases hc' : a=counter
      · subst a; rcases hc with rfl|rfl <;> simp [countResult,r₂,r₁]
      · by_cases hn' : a=number
        · subst a; rcases hc with rfl|rfl <;> simp [countResult,r₂,r₁]
        · simp [countResult,r₂,r₁,StackMachine.set,ho,hc',hn']
  rw [hout] at he
  have hall := exec_seq (readUnary input number) (seq (copy number counter scratch) emitNumber)
    hread (exec_seq (copy number counter scratch) emitNumber hcopy he)
  refine ⟨(r number).length+2*n+4+((r₁ counter).length+5*(r₁ number).length+6+time),?_,hall⟩
  have hcounter : r₁ counter=r counter := by rcases hc with rfl|rfl <;> simp [r₁]
  simp only [hclean.number_nil,List.length_nil,hcounter,r₁,StackMachine.set_same,List.length_replicate]
  omega

theorem readCount_failure (counter : Reg) (r : Store) (hclean : Clean r)
    (hp : SAT.readNat (r input)=none) :
    ∃ out, Exec (readCount counter) (readCount counter).start r (2*(r input).length+4) (false,out) := by
  let out := set (set r input []) number (List.replicate (r input).length true)
  have he := exec_readUnary_malformed input number (by decide) (r input).length r (readNat_none_eq hp)
  have hf := exec_seq_failure (readUnary input number) (seq (copy number counter scratch) emitNumber) he
  refine ⟨out,?_⟩
  rw [hclean.number_nil,List.length_nil,Nat.zero_add] at hf
  exact hf

abbrev LiteralBranchLabel := Sum Bool (Sum (Sum Bool (Fin 4)) (Sum Bool (Sum UpdateMaxLabel EmitNumberLabel)))
def literalBranch (sign : Bool) : Program 10 LiteralBranchLabel :=
  seq (pop input) (seq (readUnary input number)
    (seq (push output (!sign)) (seq updateMax emitNumber)))
def literalBranchEncoding : Encoding LiteralBranchLabel :=
  Encoding.bool.sum (readUnaryEncoding.sum (Encoding.bool.sum (updateMaxEncoding.sum emitNumberEncoding)))

abbrev LiteralLabel := Sum Unit (Sum Unit (Sum LiteralBranchLabel LiteralBranchLabel))
def literal : Program 10 LiteralLabel :=
  peekCase input (stop 10 false) (literalBranch false) (literalBranch true)
def literalEncoding : Encoding LiteralLabel :=
  Encoding.unit.sum (Encoding.unit.sum (literalBranchEncoding.sum literalBranchEncoding))

def literalResult (r : Store) (l : SAT.Literal) (rest : Word) : Store :=
  set (set (set (set r input rest) number []) maximum
    (List.replicate (max (l.var+1) (r maximum).length) true)) output
    ((BinarySource.encodeLiteral l).reverse++r output)

theorem literalBranch_success (l : SAT.Literal) (rest : Word) (r : Store)
    (hclean : Clean r) (hm : r maximum = List.replicate (r maximum).length true)
    (hp : r input=SAT.encodeLiteral l++rest) :
    ∃ time, time ≤ 40*l.var+5*(r maximum).length+79 ∧
      Exec (literalBranch l.positive) (literalBranch l.positive).start r time
        (true,literalResult r l rest) := by
  let r₁ := set r input (SAT.writeNat l.var++rest)
  let r₂ := set (set r₁ input rest) number (List.replicate l.var true)
  let r₃ := set r₂ output ((!l.positive)::r₂ output)
  let r₄ := set (set r₃ work []) maximum
    (List.replicate (max (l.var+1) (r maximum).length) true)
  have hpop := exec_pop input r
  have htail : (r input).tail = SAT.writeNat l.var++rest := by simp [hp,SAT.encodeLiteral]
  rw [htail] at hpop
  have hread := exec_readUnary_encoded input number (by decide) l.var rest r₁ (by simp [r₁])
  have hpush := exec_push output (!l.positive) r₂
  obtain ⟨tm,hmTime,hmax⟩ := updateMax_exec l.var (r maximum).length r₃
    (by simp [r₃,r₂]) (by simpa [r₃,r₂,r₁] using hm)
    (by simpa [r₃,r₂,r₁] using hclean.scratch_nil)
  obtain ⟨te,heTime,hemit⟩ := emitNumber_exec l.var r₄
    (by simp [r₄,r₃,r₂])
    (by simpa [r₄,r₃,r₂,r₁] using hclean.quotient_nil)
    (by simpa [r₄,r₃,r₂,r₁] using hclean.zeros_nil)
    (by simpa [r₄,r₃,r₂,r₁] using hclean.token_nil)
  have hout : set (set r₄ number []) output ((encodeNat l.var).reverse++r₄ output) =
      literalResult r l rest := by
    funext a
    by_cases ho : a=output
    · subst a
      simp [literalResult,BinarySource.encodeLiteral,r₄,r₃,r₂,r₁,List.reverse_cons,List.append_assoc]
    · by_cases hm' : a=maximum
      · subst a; simp [literalResult,r₄,ho]
      · by_cases hn : a=number
        · subst a; simp [literalResult,ho,hm']
        · by_cases hw : a=work
          · subst a; simp [literalResult,r₄,r₃,r₂,r₁,hclean.work_nil]
          · simp [literalResult,r₄,r₃,r₂,r₁,StackMachine.set,ho,hm',hn,hw]
  rw [hout] at hemit
  have hall := exec_seq (pop input)
    (seq (readUnary input number) (seq (push output (!l.positive)) (seq updateMax emitNumber)))
    hpop (exec_seq (readUnary input number) (seq (push output (!l.positive)) (seq updateMax emitNumber))
      hread (exec_seq (push output (!l.positive)) (seq updateMax emitNumber) hpush
        (exec_seq updateMax emitNumber hmax hemit)))
  refine ⟨2+((r₁ number).length+2*l.var+4+(2+(tm+te))),?_,hall⟩
  have hnumber : r₁ number=[] := by simpa [r₁] using hclean.number_nil
  have hwork : r₃ work=[] := by simpa [r₃,r₂,r₁] using hclean.work_nil
  simp only [hwork,List.length_nil] at hmTime
  simp only [hnumber,List.length_nil]
  omega

theorem literal_success (l : SAT.Literal) (rest : Word) (r : Store)
    (hclean : Clean r) (hm : r maximum=List.replicate (r maximum).length true)
    (hp : SAT.readLiteral (r input)=some (l,rest)) :
    ∃ time, time ≤ 40*l.var+5*(r maximum).length+80 ∧
      Exec literal literal.start r time (true,literalResult r l rest) := by
  have hword := SAT.readLiteral_eq_some hp
  obtain ⟨time,ht,he⟩ := literalBranch_success l rest r hclean hm hword
  refine ⟨time+1,by omega,?_⟩
  cases hs : l.positive with
  | false =>
    have hw : r input=false::(SAT.writeNat l.var++rest) := by simpa [SAT.encodeLiteral,hs] using hword
    exact exec_peekCase_zero input (stop 10 false) (literalBranch false) (literalBranch true)
      hw (by simpa [hs] using he)
  | true =>
    have hw : r input=true::(SAT.writeNat l.var++rest) := by simpa [SAT.encodeLiteral,hs] using hword
    exact exec_peekCase_one input (stop 10 false) (literalBranch false) (literalBranch true)
      hw (by simpa [hs] using he)

theorem literalBranch_failure (sign : Bool) (tail : Word) (r : Store)
    (hclean : Clean r) (hin : r input=sign::tail) (hp : SAT.readNat tail=none) :
    ∃ out, Exec (literalBranch sign) (literalBranch sign).start r (2*tail.length+6) (false,out) := by
  let r₁ := set r input tail
  have hpop := exec_pop input r
  have ht : (r input).tail=tail := by simp [hin]
  rw [ht] at hpop
  have hparse := exec_readUnary_malformed input number (by decide) tail.length r₁
    (by simpa [r₁] using readNat_none_eq hp)
  have hfail := exec_seq_failure (readUnary input number)
    (seq (push output (!sign)) (seq updateMax emitNumber)) hparse
  have hall := exec_seq (pop input)
    (seq (readUnary input number) (seq (push output (!sign)) (seq updateMax emitNumber))) hpop hfail
  refine ⟨set (set r₁ input []) number (List.replicate tail.length true),?_⟩
  have hnum : r₁ number=[] := by simpa [r₁] using hclean.number_nil
  rw [hnum,List.length_nil,Nat.zero_add] at hall
  have hc : 2+(2*tail.length+4)=2*tail.length+6 := by omega
  rw [hc] at hall
  exact hall

theorem literal_failure (r : Store) (hclean : Clean r)
    (hp : SAT.readLiteral (r input)=none) :
    ∃ time out, time ≤ 2*(r input).length+7 ∧ Exec literal literal.start r time (false,out) := by
  cases hin : r input with
  | nil =>
    refine ⟨2,r,by omega,?_⟩
    exact exec_peekCase_empty input (stop 10 false) (literalBranch false) (literalBranch true)
      hin (exec_stop 10 false r)
  | cons sign tail =>
    have hnat : SAT.readNat tail=none := by
      cases hn : SAT.readNat tail with
      | none => rfl
      | some pair => obtain ⟨n,rest⟩ := pair; simp [SAT.readLiteral,hin,hn] at hp
    obtain ⟨out,he⟩ := literalBranch_failure sign tail r hclean hin hnat
    refine ⟨2*tail.length+7,out,by simp only [hin,List.length_cons]; omega,?_⟩
    cases sign with
    | false => exact exec_peekCase_zero input (stop 10 false) (literalBranch false) (literalBranch true) hin he
    | true => exact exec_peekCase_one input (stop 10 false) (literalBranch false) (literalBranch true) hin he

end ConvexUnfolding.MachineCounting.Serializer
