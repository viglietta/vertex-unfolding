import VertexDecision.TenEndWidth

noncomputable section
namespace VertexDecision.Ten.End
open Flare

variable {d δ y z : ℝ}

def base {m : ℕ} [NeZero m] (i : Fin m) : ℝ :=
  if i=1 ∨ i=2 then 6/25 else 36/25

def bar {m : ℕ} [NeZero m] (k i : Fin m) : ℝ :=
  if i=k ∨ i+1=k then 19/100000000000 else base i

def link {m : ℕ} [NeZero m] (δ : ℝ) (i : Fin m) : ℝ :=
  if i=5 ∨ i=6 then δ/2 else base i

def Spans {m : ℕ} [NeZero m] (g : Fin m → V2) (w : Fin m → ℝ) :=
  ∀ i, (i ≠ 2 → (g 2).2 < (g i).2) ∧ |(g i).2 - (g (i+1)).2| < w i

private theorem bend_tip (a : Range d δ) :
    0 < H d δ * τ δ * (1-τ δ) ∧ H d δ * τ δ * (1-τ δ) ≤ H d δ := by
  have hi : τ δ ≤ 1 := by linarith only [a.tiny]
  have l : 0 < 1-τ δ := by linarith only [a.tiny]
  have p := mul_pos a.bend_pos a.positive
  exact ⟨mul_pos p l,(mul_le_of_le_one_right p.le (by linarith only [a.positive])).trans
    (mul_le_of_le_one_right a.bend_pos.le hi)⟩

set_option maxHeartbeats 1000000 in
theorem comparison_spans (a : Range d δ)
    (l : 277/100 ≤ y) (m : y ≤ 298/100) (r : 277/100 ≤ z) (s : z ≤ 298/100) :
    Spans (shape d δ (flat d y z) comparison) base := by
  intro i
  rw [abs_lt]
  fin_cases i <;>
    norm_num [shape,expand,flat,comparison,frac,bend,base,Fin.reduceFinMk,Fin.reduceAdd] <;>
    repeat' first | apply And.intro | linarith only [a.pos,a.small,a.bend_hi,a.bend_pos,l,m,r,s]

set_option maxHeartbeats 1000000 in
theorem upperR_spans (a : Range d δ) :
    Spans (shape d δ (upperR d) pointed) base := by
  intro i
  rw [abs_lt]
  fin_cases i <;>
    norm_num [shape,expand,upperR,jawR,front,pointed,frac,bend,base,Fin.reduceFinMk,Fin.reduceAdd] <;>
    repeat' first | apply And.intro | linarith only [a.pos,a.small,a.bend_hi,a.bend_pos]

set_option maxHeartbeats 1000000 in
theorem upperL_spans (a : Range d δ) :
    Spans (shape d δ (upperL d) pointed) base := by
  intro i
  rw [abs_lt]
  fin_cases i <;>
    norm_num [shape,expand,upperL,jawL,front,pointed,frac,bend,base,Fin.reduceFinMk,Fin.reduceAdd] <;>
    repeat' first | apply And.intro | linarith only [a.pos,a.small,a.bend_hi,a.bend_pos]

set_option maxHeartbeats 1000000 in
theorem fixedR_spans (a : Range d δ) (tiny : δ ≤ 1/10000000000) :
    Spans (shape d δ (fixedR d) lowerR) (bar 7) := by
  intro i
  have t : τ δ ≤ 1/10000000000000 := by unfold τ; linarith only [tiny]
  obtain ⟨p,q⟩ := bend_tip a
  rw [abs_lt]
  fin_cases i <;>
    norm_num [shape,expand,fixedR,jawR,front,lowerR,frac,bend,bar,base,Fin.reduceFinMk,Fin.reduceAdd] <;>
    repeat' first | apply And.intro | linarith only [a.pos,a.small,a.bend_hi,a.bend_pos,p,q,t,a.positive]

set_option maxHeartbeats 1000000 in
theorem fixedL_spans (a : Range d δ) (tiny : δ ≤ 1/10000000000) :
    Spans (shape d δ (fixedL d) lowerL) (bar 6) := by
  intro i
  have t : τ δ ≤ 1/10000000000000 := by unfold τ; linarith only [tiny]
  obtain ⟨p,q⟩ := bend_tip a
  rw [abs_lt]
  fin_cases i <;>
    norm_num [shape,expand,fixedL,jawL,front,lowerL,frac,bend,bar,base,Fin.reduceFinMk,Fin.reduceAdd] <;>
    repeat' first | apply And.intro | linarith only [a.pos,a.small,a.bend_hi,a.bend_pos,p,q,t,a.positive]

set_option maxHeartbeats 1000000 in
theorem tether_spans (a : Range d δ) :
    Spans (shape d δ (tether d δ) pointed) (link δ) := by
  intro i
  rw [abs_lt]
  fin_cases i <;>
    norm_num [shape,expand,tether,front,pointed,frac,bend,link,base,Fin.reduceFinMk,Fin.reduceAdd] <;>
    repeat' first | apply And.intro | linarith only [a.pos,a.small,a.bend_hi,a.bend_pos,a.low,a.top]

theorem tether_top (a : Range d δ) (i : Fin 9) (ne : i ≠ 6) :
    (shape d δ (tether d δ) pointed i).2 < (shape d δ (tether d δ) pointed 6).2 := by
  revert ne
  fin_cases i <;>
    norm_num [shape,expand,tether,front,pointed,frac,bend,Fin.reduceFinMk,Fin.reduceAdd] <;>
    linarith only [a.pos,a.small,a.bend_hi,a.bend_pos,a.low,a.top]

end VertexDecision.Ten.End
