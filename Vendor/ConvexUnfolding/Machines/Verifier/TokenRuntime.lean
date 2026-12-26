module

public import ConvexUnfolding.Machines.Verifier.Lookup

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Counted field parsing and literal verification in the full thirteen-register
machine. Successful literal checks preserve the complete certificate.
-/

@[expose] public section
namespace ConvexUnfolding.CNSVerifier.Full

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set branch)

structure Bounded (B : Nat) (r : Store) : Prop where
  clean : Clean r
  certificate_le : (r certificate).length≤B
  source_flag : (r source).length+(r flag).length≤B
  outer_le : (r outer).length≤B
  inner_le : (r inner).length≤B
  budget_le : (r budget).length≤B
  global_eq : r global=unary B

theorem Bounded.source_le {B : Nat} {r : Store} (h : Bounded B r) : (r source).length≤B := by
  have hh:=h.source_flag; omega

theorem Bounded.flag_le {B : Nat} {r : Store} (h : Bounded B r) : (r flag).length≤B := by
  have hh:=h.source_flag; omega

theorem Clean.source {r : Store} (h : Clean r) (tail : Word) : Clean (set r source tail) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  constructor <;> simp_all

theorem Bounded.pop_source {B : Nat} {r : Store} (h : Bounded B r) (b : Bool) (tail : Word)
    (hr : r source=b::tail) : Bounded B (set r source tail) := by
  refine ⟨h.clean.source tail,?_,?_,?_,?_,?_,?_⟩
  · simpa using h.certificate_le
  · have hh:=h.source_flag; simp only [hr,List.length_cons,flag] at hh; simp; omega
  · simpa using h.outer_le
  · simpa using h.inner_le
  · simpa using h.budget_le
  · simpa using h.global_eq

def Realizes (expected : Option Store) (b : Bool) (out : Store) : Prop :=
  match expected with
  | none => b=false
  | some q => b=true ∧ out=q

abbrev CountLabel := Sum GammaLabel (Sum Bool (Fin 4))
def readCount (counter : Reg) : Program 12 CountLabel :=
  seq readGamma (seq (clear counter) (transfer value counter))
def countEncoding : Encoding CountLabel := gammaEncoding.sum (Encoding.bool.sum (Encoding.fin 3))

def countFinish (B : Nat) (counter : Reg) (r : Store) (n : Nat) (tail : Word) : Store :=
  set (set (set (set r source tail) value []) budget (unary (B-n))) counter (unary n)

def countStep (B : Nat) (counter : Reg) (r : Store) : Option Store := do
  let (n,tail) ← decodeBounded B (r source)
  pure (countFinish B counter r n tail)

def countCost (B : Nat) := gammaCost B+3*B+4

theorem readCount_runs (B : Nat) (counter : Reg) (hc : counter=outer ∨ counter=inner)
    (r : Store) (h : Bounded B r) :
    ∃ time b out, time≤countCost B ∧ Exec (readCount counter) (readCount counter).start r time (b,out) ∧
      Realizes (countStep B counter r) b out := by
  obtain ⟨time,b,mid,ht,he,hs⟩:=readGamma_runs B r h.clean h.global_eq h.source_le h.budget_le
  cases hp : decodeBounded B (r source) with
  | none =>
    have hb : b=false := by simpa [GammaResult,hp] using hs
    subst b
    have hall:=exec_seq_failure readGamma (seq (clear counter) (transfer value counter)) he
    exact ⟨time,false,mid,by unfold countCost; omega,hall,by simp [Realizes,countStep,hp]⟩
  | some pair =>
    obtain ⟨n,tail⟩:=pair
    have hmid : b=true ∧ mid=gammaFinish B r n tail := by simpa [GammaResult,hp] using hs
    obtain ⟨rfl,rfl⟩:=hmid
    let r₁:=set (gammaFinish B r n tail) counter []
    have hclear:=exec_clear counter (gammaFinish B r n tail)
    have hn : value≠counter := by rcases hc with rfl|rfl <;> decide
    have htr:=exec_transfer value counter hn r₁
    have hout : set (set r₁ value []) counter ((r₁ value).reverse++r₁ counter)=
        countFinish B counter r n tail := by
      funext a
      by_cases hct : a=counter
      · subst a; rcases hc with rfl|rfl <;> simp [countFinish,r₁,gammaFinish]
      · by_cases hv : a=value
        · subst a; rcases hc with rfl|rfl <;> simp [countFinish,r₁,gammaFinish]
        · simp [countFinish,r₁,gammaFinish,StackMachine.set,hct,hv]
    rw [hout] at htr
    have hall:=exec_seq readGamma (seq (clear counter) (transfer value counter)) he
      (exec_seq (clear counter) (transfer value counter) hclear htr)
    refine ⟨time+((gammaFinish B r n tail counter).length+2+(2*(r₁ value).length+2)),
      true,countFinish B counter r n tail,?_,hall,?_⟩
    · have hnB: n≤B:=(decodeBounded_size B (r source) n tail hp).1
      have hcounter : (r counter).length≤B := by rcases hc with rfl|rfl; exact h.outer_le; exact h.inner_le
      have hcounter' : gammaFinish B r n tail counter=r counter := by
        rcases hc with rfl|rfl <;> simp [gammaFinish]
      have hval : r₁ value=unary n := by rcases hc with rfl|rfl <;> simp [r₁,gammaFinish]
      rw [hcounter',hval,List.length_replicate]
      unfold countCost
      omega
    · simp [Realizes,countStep,hp]

def literalFinish (B : Nat) (r : Store) (l : SAT.Literal) (tail : Word) : Store :=
  set (set (set (set (set r source tail) value []) work []) budget (unary (B-l.var))) flag
    (if literalValue l.positive (r certificate) l.var then true::r flag else r flag)

def literalStep (B : Nat) (r : Store) : Option Store :=
  match r source with
  | [] => none
  | negative::bits => do
    let (n,tail) ← decodeBounded B bits
    if n<(r certificate).length then some (literalFinish B r ⟨n,!negative⟩ tail) else none

abbrev LiteralBranchLabel := Sum Bool (Sum GammaLabel LookupLabel)
def literalBranch (negative : Bool) : Program 12 LiteralBranchLabel :=
  seq (pop source) (seq readGamma (lookup (!negative)))
def literalBranchEncoding : Encoding LiteralBranchLabel := Encoding.bool.sum (gammaEncoding.sum lookupEncoding)
abbrev LiteralLabel := Sum Unit (Sum Unit (Sum LiteralBranchLabel LiteralBranchLabel))
def literal : Program 12 LiteralLabel :=
  peekCase source (stop 12 false) (literalBranch false) (literalBranch true)
def literalEncoding : Encoding LiteralLabel :=
  Encoding.unit.sum (Encoding.unit.sum (literalBranchEncoding.sum literalBranchEncoding))

def literalCost (B : Nat) := gammaCost B+10*B+23

theorem literalBranch_runs (B : Nat) (negative : Bool) (bits : Word) (r : Store)
    (h : Bounded B r) (hr : r source=negative::bits) :
    ∃ time b out, time≤gammaCost B+10*B+22 ∧
      Exec (literalBranch negative) (literalBranch negative).start r time (b,out) ∧
      Realizes (literalStep B r) b out := by
  let r₁:=set r source bits
  have hpop:=exec_pop source r
  have htail : (r source).tail=bits := by simp [hr]
  rw [htail] at hpop
  have h₁ : Bounded B r₁:=h.pop_source negative bits hr
  obtain ⟨tg,b,mid,htg,heg,hsg⟩:=readGamma_runs B r₁ h₁.clean h₁.global_eq h₁.source_le h₁.budget_le
  have hbits : r₁ source=bits := by simp [r₁]
  cases hp : decodeBounded B bits with
  | none =>
    have hb : b=false := by simpa [GammaResult,hbits,hp] using hsg
    subst b
    have hfail:=exec_seq_failure readGamma (lookup (!negative)) heg
    have hall:=exec_seq (pop source) (seq readGamma (lookup (!negative))) hpop hfail
    exact ⟨2+tg,false,mid,by omega,hall,by simp [literalStep,hr,hp,Realizes]⟩
  | some pair =>
    obtain ⟨n,tail⟩:=pair
    have hmid : b=true ∧ mid=gammaFinish B r₁ n tail := by simpa [GammaResult,hbits,hp] using hsg
    obtain ⟨rfl,rfl⟩:=hmid
    let r₂:=gammaFinish B r₁ n tail
    have hval : r₂ value=unary n := by simp [r₂,gammaFinish]
    have hw : r₂ work=[] := by simpa [r₂,gammaFinish,r₁] using h.clean.work_nil
    have hs : r₂ scratch=[] := by simpa [r₂,gammaFinish,r₁] using h.clean.scratch_nil
    have hc : (r₂ certificate).length≤B := by simpa [r₂,gammaFinish,r₁] using h.certificate_le
    obtain ⟨tl,b,out,htl,hel,hsl⟩:=lookup_runs B (!negative) n r₂ hval hw hs
      (decodeBounded_size B bits n tail hp).1 hc
    have hall:=exec_seq (pop source) (seq readGamma (lookup (!negative))) hpop
      (exec_seq readGamma (lookup (!negative)) heg hel)
    refine ⟨2+(tg+tl),b,out,by omega,hall,?_⟩
    have hcert : r₂ certificate=r certificate := by simp [r₂,gammaFinish,r₁]
    by_cases hv : n<(r certificate).length
    · have hsuc : b=true ∧ out=lookupFinish (!negative) n r₂ := by
        simpa [LookupResult,hcert,hv] using hsl
      have hout : lookupFinish (!negative) n r₂=literalFinish B r ⟨n,!negative⟩ tail := by
        funext a
        by_cases hf : a=flag
        · subst a; simp [lookupFinish,literalFinish,r₂,gammaFinish,r₁]
        · by_cases hb : a=budget
          · subst a; simp [lookupFinish,literalFinish,r₂,gammaFinish,r₁]
          · by_cases hw : a=work
            · subst a; simp [lookupFinish,literalFinish]
            · by_cases hv' : a=value
              · subst a; simp [lookupFinish,literalFinish]
              · simp [lookupFinish,literalFinish,r₂,gammaFinish,r₁,StackMachine.set,hf,hb,hw,hv']
      simpa [literalStep,hr,hp,hv,Realizes,hout] using hsuc
    · have hb : b=false := by simpa [LookupResult,hcert,hv] using hsl
      simp [literalStep,hr,hp,hv,Realizes,hb]

theorem literal_runs (B : Nat) (r : Store) (h : Bounded B r) :
    ∃ time b out, time≤literalCost B ∧ Exec literal literal.start r time (b,out) ∧
      Realizes (literalStep B r) b out := by
  cases hr : r source with
  | nil =>
    refine ⟨2,false,r,?_,?_,?_⟩
    · unfold literalCost; omega
    · exact exec_peekCase_empty source (stop 12 false) (literalBranch false) (literalBranch true)
        hr (exec_stop 12 false r)
    · simp [literalStep,hr,Realizes]
  | cons negative bits =>
    obtain ⟨time,b,out,ht,he,hs⟩:=literalBranch_runs B negative bits r h hr
    refine ⟨time+1,b,out,by unfold literalCost; omega,?_,hs⟩
    cases negative with
    | false => exact exec_peekCase_zero source (stop 12 false) (literalBranch false) (literalBranch true) hr he
    | true => exact exec_peekCase_one source (stop 12 false) (literalBranch false) (literalBranch true) hr he

end ConvexUnfolding.CNSVerifier.Full
