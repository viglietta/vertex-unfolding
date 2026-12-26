import VertexDecision.TenEndSpan

noncomputable section
namespace VertexDecision.Ten.End
open Flare

variable {d δ h t u : ℝ}

theorem norm_identity (a b : V2) (h t u : ℝ) :
    sq2 (bend h a b u-bend h a b t) =
      (u-t)^2*(1+(h*(1-t-u))^2)*sq2 (b-a) := by
  simp only [bend,sq2,dot2,Prod.fst_sub,Prod.snd_sub]
  ring

theorem norm_bound (a b : V2) (pos : 0 < h) (sm : h ≤ 1/100)
    (p : 0 ≤ t) (q : t ≤ u) (l : u ≤ 1) :
    sq2 (bend h a b u-bend h a b t) ≤ (u-t)^2*(10001/10000)*sq2 (b-a) := by
  rw [norm_identity]
  have z : |h*(1-t-u)| ≤ 1/100 := by
    rw [abs_mul,abs_of_pos pos]
    exact (mul_le_of_le_one_right pos.le (bend_bound p q l)).trans sm
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (square _)
  nlinarith only [sq_le_sq' (abs_le.mp z).1 (abs_le.mp z).2]

theorem segment_bound {n m : ℕ} [NeZero n] [NeZero m] (a : Range d δ)
    (f : Fin n → V2) {c : Fin m → Index n} (check : Laws c) (i : Fin m) :
    sq2 (shape d δ f c (i+1)-shape d δ f c i) ≤
    (frac (τ δ) (finish (c i) (c (i+1)))-frac (τ δ) (c i).2)^2 *
      (10001/10000)*sq2 (f ((c i).1+1)-f (c i).1) := by
  have edge : shape d δ f c (i+1) =
      bend (H d δ) (f (c i).1) (f ((c i).1+1)) (frac (τ δ) (finish (c i) (c (i+1)))) := by
    unfold shape expand finish
    rcases (check.2.2.1 i).2 with eq|⟨eq,z⟩
    · rw [ite_eq_left eq,eq]
    split
    · next e => rw [e]
    rw [eq,z]
    exact (at_zero _ _ _).trans (at_one _ _ _).symm
  rw [edge]
  have mono := increasing a.positive a.frac_bound
  exact norm_bound _ _ a.bend_pos (by linarith only [a.bend_hi])
    (mono.monotone (Fin.zero_le _)) (mono (check.2.2.1 i).1).le (mono.monotone (Fin.le_last _))

def pendantLimit (δ : ℝ) (i : Fin 9) : ℝ :=
  if i=0 ∨ i=8 then τ δ else 101/1000

theorem pendant_length (a : Range d δ) (i : Fin 9) :
    sq2 (shape d δ triangle pendant (i+1)-shape d δ triangle pendant i) <
      (pendantLimit δ i)^2 := by
  refine lt_of_le_of_lt (segment_bound a triangle pendant_laws i) ?_
  have k := mul_le_mul_of_nonneg_right a.tiny a.positive.le
  have p := sq_pos_of_pos a.positive
  fin_cases i <;>
    norm_num [pendantLimit,pendant,finish,frac,triangle,sq2,dot2,Fin.reduceFinMk,Fin.reduceAdd] <;>
    linarith only [k,p,a.positive]

theorem lower_length (a : Range d δ) :
    sq2 (shape d δ (fixedR d) lowerR 7 - shape d δ (fixedR d) lowerR 6) < (5*τ δ)^2 ∧
    sq2 (shape d δ (fixedL d) lowerL 7 - shape d δ (fixedL d) lowerL 6) < (5*τ δ)^2 := by
  have p := sq_pos_of_pos a.positive
  refine ⟨lt_of_le_of_lt (segment_bound a (fixedR d) lowerR_laws 6) ?_,
    lt_of_le_of_lt (segment_bound a (fixedL d) lowerL_laws 6) ?_⟩ <;>
    norm_num [lowerR,lowerL,finish,frac,fixedR,fixedL,jawR,jawL,front,sq2,dot2,
      Fin.reduceFinMk,Fin.reduceAdd] <;> linarith only [p]

end VertexDecision.Ten.End
