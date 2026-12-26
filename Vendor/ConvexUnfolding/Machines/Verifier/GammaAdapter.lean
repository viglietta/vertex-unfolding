module

public import ConvexUnfolding.Machines.Verifier.Registers

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

Budget reset and framed reuse of the concrete bounded gamma decoder inside
the full verifier. The immutable budget is the original paired-input length.
-/

@[expose] public section
namespace ConvexUnfolding.CNSVerifier.Full

open Complexity Complexity.StackProgram Complexity.StackWords
open Complexity.StackMachine (set)

abbrev GammaLabel := Sum (Sum Bool (Sum (Fin 4) (Fin 6))) (Fin 18)
def readGamma : Program 12 GammaLabel :=
  seq (copy global budget scratch) (liftProgram gammaEmbedding decoder)
def gammaEncoding : Encoding GammaLabel := copyMapEncoding.sum (Encoding.fin 17)

def gammaFinish (B : Nat) (r : Store) (n : Nat) (tail : Word) : Store :=
  set (set (set r source tail) value (unary n)) budget (unary (B-n))

def GammaResult (B : Nat) (r : Store) (b : Bool) (out : Store) : Prop :=
  match decodeBounded B (r source) with
  | none => b=false
  | some (n,tail) => b=true ∧ out=gammaFinish B r n tail

def gammaCost (B : Nat) := 8*B+8+(B+1)*stepCost B

theorem gamma_pull_start (B : Nat) (r : Store) (h : Clean r)
    (hg : r global=unary B) :
    pull gammaEmbedding (set r budget (r global))=regs (r source) [] [] (unary B) [] [] := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  simp [funext_iff,Fin.forall_fin_succ,pull,gammaEmbedding,regs,hg,h3,h4,h5,h6]

theorem gamma_finish_eq (B n : Nat) (tail : Word) (r out : Store) (h : Clean r)
    (hp : pull gammaEmbedding out=regs tail [] (unary n) (unary (B-n)) [] [])
    (hf : Frame gammaEmbedding (set r budget (r global)) out) : out=gammaFinish B r n tail := by
  have h0:=congrArg (fun q : CNSVerifier.Store=>q 0) hp
  have h8:=congrArg (fun q : CNSVerifier.Store=>q 1) hp
  have h9:=congrArg (fun q : CNSVerifier.Store=>q 2) hp
  have h10:=congrArg (fun q : CNSVerifier.Store=>q 3) hp
  have h11:=congrArg (fun q : CNSVerifier.Store=>q 4) hp
  have h12:=congrArg (fun q : CNSVerifier.Store=>q 5) hp
  simp only [pull,gammaEmbedding] at h0 h8 h9 h10 h11 h12
  change out 10=unary (B-n) at h10
  change out 11=[] at h11
  change out 12=[] at h12
  have h1:=hf 1 (by decide)
  have h2:=hf 2 (by decide)
  have h3:=hf 3 (by decide)
  have h4:=hf 4 (by decide)
  have h5:=hf 5 (by decide)
  have h6:=hf 6 (by decide)
  have h7:=hf 7 (by decide)
  rcases h with ⟨hc1,hc2,hc3,hc4,hc5,hc6⟩
  simp_all [funext_iff,Fin.forall_fin_succ,gammaFinish,regs]

theorem readGamma_runs (B : Nat) (r : Store) (h : Clean r)
    (hg : r global=unary B) (hi : (r source).length≤B) (hb : (r budget).length≤B) :
    ∃ time b out, time≤gammaCost B ∧ Exec readGamma readGamma.start r time (b,out) ∧
      GammaResult B r b out := by
  let r₁ := set r budget (r global)
  have hcopy:=exec_copy global budget scratch (by decide) (by decide) (by decide) r h.scratch_nil
  obtain ⟨time,b,out,ht,he,hs,hf⟩ := decodeBounded_runs_lifted gammaEmbedding gammaEmbedding_injective
    B (r source) r₁ (gamma_pull_start B r h hg)
  have hall:=exec_seq (copy global budget scratch) (liftProgram gammaEmbedding decoder) hcopy he
  refine ⟨(r budget).length+5*(r global).length+6+time,b,out,?_,hall,?_⟩
  · have hm:=Nat.mul_le_mul_right (stepCost B) (Nat.add_le_add_right hi 1)
    simp only [hg,List.length_replicate] at *
    unfold gammaCost
    omega
  · cases hp : decodeBounded B (r source) with
    | none => simpa [GammaResult,DecodeResult,hp] using hs
    | some pair =>
      obtain ⟨n,tail⟩:=pair
      have hh : b=true ∧ pull gammaEmbedding out=regs tail [] (unary n) (unary (B-n)) [] [] := by
        simpa [DecodeResult,hp] using hs
      simp only [GammaResult,hp]
      exact ⟨hh.1,gamma_finish_eq B n tail r out h hh.2 hf⟩

theorem decodeBounded_size (B : Nat) (bits : Word) (n : Nat) (tail : Word)
    (h : decodeBounded B bits=some (n,tail)) : n≤B ∧ tail.length+1≤bits.length := by
  obtain ⟨hp,hn⟩:=(decodeBounded_correct B bits n tail).mp h
  exact ⟨hn,BinaryTarget.parseNat_consumes bits n tail hp⟩

end ConvexUnfolding.CNSVerifier.Full
