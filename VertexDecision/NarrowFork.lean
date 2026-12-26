import VertexDecision.NarrowOctagon

noncomputable section
namespace VertexDecision.Narrow
open Flare

def profile (δ : ℝ) : Fin 4 → V2
  | 0 => (-9/40, -7/8 + 117/80*δ)
  | 1 => (-3/20, -7/8 + 33/40*δ)
  | 2 => (0, -7/8)
  | 3 => (9/40, -7/8 + 99/80*δ)

def side (δ : ℝ) (mirror : Bool) (i : Fin 4) : V2 :=
  if mirror then (-(profile δ (3-i)).1,(profile δ (3-i)).2) else profile δ i

def forkTile (δ : ℝ) (a b c : Bool) : Fin 12 → V2
  | 0 => side δ a 0
  | 1 => side δ a 1
  | 2 => side δ a 2
  | 3 => side δ a 3
  | 4 => (-(side δ b 0).2, (side δ b 0).1)
  | 5 => (-(side δ b 1).2, (side δ b 1).1)
  | 6 => (-(side δ b 2).2, (side δ b 2).1)
  | 7 => (-(side δ b 3).2, (side δ b 3).1)
  | 8 => ((side δ c 0).2, -(side δ c 0).1)
  | 9 => ((side δ c 1).2, -(side δ c 1).1)
  | 10 => ((side δ c 2).2, -(side δ c 2).1)
  | 11 => ((side δ c 3).2, -(side δ c 3).1)

def pinIndex (mirror : Bool) : Fin 12 := if mirror then 1 else 2

private theorem three_points {S : Set V2} (p : ((0,-7/8) : V2) ∈ S)
    (r : ((7/8,0) : V2) ∈ S) (l : ((-7/8,0) : V2) ∈ S) :
    ExceedsWidth S (7/10) := by
  intro v h
  by_contra! bad
  have a := bad _ r _ l
  have b := bad _ l _ r
  have c := bad _ r _ p
  have d := bad _ p _ r
  have e := bad _ p _ l
  have f := bad _ l _ p
  simp only [dot2,Prod.fst_sub,Prod.snd_sub] at a b c d e f
  have x : v.1*v.1 ≤ 4/25 := by
    nlinarith only [mul_nonneg (show 0 ≤ 2/5-v.1 by linarith only [a])
      (show 0 ≤ 2/5+v.1 by linarith only [b])]
  have y : v.2*v.2 ≤ 16/25 := by
    nlinarith only [mul_nonneg (show 0 ≤ 4/5-v.2 by linarith only [c,f])
      (show 0 ≤ 4/5+v.2 by linarith only [d,e])]
  unfold sq2 dot2 at h
  linarith only [x,y,h]

theorem fork_width {S : Set V2} {δ : ℝ} {a b c : Bool}
    (keep : ∀ i, forkTile δ a b c i ∈ S) : ExceedsWidth S (7/10) := by
  apply three_points
  · cases a
    · exact keep 2
    · simpa [forkTile,side,profile,Fin.reduceSub] using keep 1
  · cases b
    · simpa [forkTile,side,profile,neg_div] using keep 6
    · simpa [forkTile,side,profile,Fin.reduceSub,neg_div] using keep 5
  cases c
  · simpa [forkTile,side,profile] using keep 10
  · simpa [forkTile,side,profile,Fin.reduceSub] using keep 9

set_option maxHeartbeats 1200000 in
theorem fork_span {δ : ℝ} (lo : 0 < δ) (hi : δ ≤ 1/10000)
    (a b c : Bool) (i : Fin 12) :
    |(forkTile δ a b c i).2 - (forkTile δ a b c (i+1)).2| < 7/10 ∧
    (i ≠ pinIndex a → (forkTile δ a b c (pinIndex a)).2 < (forkTile δ a b c i).2) := by
  fin_cases i <;> cases a <;>
    norm_num [forkTile,pinIndex,side,profile,Fin.reduceAdd,Fin.reduceSub,abs_lt] <;>
    (try split_ifs) <;> norm_num [profile,Fin.reduceSub,abs_of_pos lo] <;> repeat' first | constructor | linarith

end VertexDecision.Narrow
