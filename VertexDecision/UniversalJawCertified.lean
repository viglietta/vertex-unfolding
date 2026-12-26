import VertexDecision.UniversalJawBase

noncomputable section
namespace VertexDecision.Universal.Jaw
open Flare Ten.End

variable {d δ : ℝ}

set_option maxHeartbeats 1600000 in
theorem spans (a : Range d δ) (tiny : δ ≤ 1/10000000000) (left : Bool) :
    Spans (outline d δ left) (bar (tip left)) := by
  intro i
  have t : τ δ ≤ 1/10000000000000 := by unfold τ; linarith only [tiny]
  have p := mul_pos (mul_pos a.bend_pos a.positive)
    (show 0 < 1-τ δ by linarith only [a.tiny])
  have q : H d δ * τ δ * (1 - τ δ) ≤ H d δ :=
    (mul_le_of_le_one_right (mul_pos a.bend_pos a.positive).le
      (by linarith only [a.positive])).trans
      (mul_le_of_le_one_right a.bend_pos.le (by linarith only [a.tiny]))
  rw [abs_lt]
  cases left <;> fin_cases i <;>
    norm_num [outline,lower,tip,lip,rise,shape,expand,jawR,jawL,front,lowerR,lowerL,
      frac,bend,bar,base,Fin.reduceFinMk,Fin.reduceAdd] <;>
    repeat' first | apply And.intro | linarith only [a.pos,a.small,a.bend_hi,a.bend_pos,p,q,t,a.positive]

theorem certified (a : Range d δ) (tiny : δ ≤ 1/10000000000) (left : Bool) :
    Certified (outline d δ left) (bar (tip left)) 2 (36/25) :=
  (spans a tiny left).certified (strict a left) (wide a left)

theorem both (a : Range d δ) (tiny : δ ≤ 1/10000000000) (left : Bool) :
    Certified (outline d δ left) (bar (tip left)) 2 (36/25) ∧
    Certified (upper d δ left) base 2 (36/25) := by
  refine ⟨certified a tiny left,?_⟩
  cases left
  · exact (ends a tiny).2.2.2.1
  exact (ends a tiny).2.2.1

end VertexDecision.Universal.Jaw
