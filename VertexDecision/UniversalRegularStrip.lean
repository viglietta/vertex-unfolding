import VertexDecision.UniversalRegular

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

variable {δ : ℝ} {a b c e : Option Bool} {x y z : V2}

theorem strip (s : Small δ) (m : z ∈ part δ a) :
    band z ∧ (z = finish δ a ∨ z.1 + 3/40 ≤ (finish δ a).1) ∧
      (z = start δ a ∨ (start δ a).1 + 3/40 ≤ z.1) ∧
      (z = pin ∨ -7/8 < z.2) := by
  rcases a with _|(_|_) <;> simp [part] at m
  · subst z; norm_num [band,start,finish,pin]
  all_goals rcases m with rfl|rfl|rfl|rfl <;>
    norm_num [band,start,finish,pin,Narrow.side,Narrow.profile,Fin.reduceSub] <;>
    repeat' first | apply And.intro | linarith only [s.cap,s.pos]

theorem ends (s : Small δ) (a : Mode) : band (start δ a) ∧ band (finish δ a) ∧
    (start δ a).1 ≤ 0 ∧ 0 ≤ (finish δ a).1 := by
  rcases a with _|(_|_) <;>
    norm_num [band,start,finish,pin,Narrow.side,Narrow.profile,Fin.reduceSub] <;>
    repeat' first | apply And.intro | linarith only [s.cap,s.pos]

theorem behind (s : Small δ) (m : z ∈ region δ a b c e) (n : z ∉ part δ a) :
    -7/8 ≤ z.1 ∧ z.1 ≤ 7/8 ∧ -9/40 ≤ z.2 := by
  rcases (mem.mp m).resolve_left n with ⟨x,h,rfl⟩|⟨x,h,rfl⟩|⟨x,h,rfl⟩
  all_goals
    obtain ⟨l,r,t,u⟩ := (strip s h).1
    simp only [turn]
    refine ⟨?_,?_,?_⟩
    all_goals linarith

theorem low (s : Small δ) (m : z ∈ region δ a b c e) (n : z ≠ pin) :
    pin.2 < z.2 := by
  by_cases h : z ∈ part δ a
  · exact (strip s h).2.2.2.resolve_left n
  exact lt_of_lt_of_le (by norm_num [pin]) (behind s m h).2.2

end VertexDecision.Universal.Regular
