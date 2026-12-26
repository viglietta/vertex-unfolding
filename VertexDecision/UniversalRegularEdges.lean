import VertexDecision.UniversalRegularBevel

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

variable {δ : ℝ} {a b c e : Option Bool} {x y z : V2}

theorem corner (s : Small δ) : StrictSide (region δ a b c e) (finish δ a) (turn (start δ b)) := by
  intro w hw
  have i := ends s a
  have j := ends s b
  by_cases u : w = finish δ a
  · exact Or.inl u
  by_cases v : w = turn (start δ b)
  · exact Or.inr (Or.inl v)
  refine .inr (.inr (bevel i.2.1 j.1 i.2.2.2 j.2.2.1 ?_))
  rcases mem.mp hw with k|⟨p,k,rfl⟩|⟨p,k,rfl⟩|⟨p,k,rfl⟩
  · exact .inl ⟨(strip s k).2.1.resolve_left u,(strip s k).1.2.2.1⟩
  · exact .inr (.inl ⟨(strip s k).2.2.1.resolve_left (fun g => v (congrArg turn g)),
      by simp [turn]; linarith only [(strip s k).1.2.2.1]⟩)
  · right; right; left
    simp only [turn]
    exact ⟨by linarith only [(strip s k).1.1],by linarith only [(strip s k).1.2.2.2]⟩
  right; right; right
  simp only [turn]
  exact ⟨by linarith only [(strip s k).1.2.2.2],by linarith only [(strip s k).1.2.1]⟩

theorem profileEdge (s : Small δ) (p : x ∈ part δ a) (q : y ∈ part δ a)
    (h : x.1 + 3/40 ≤ y.1)
    (k : ∀ z ∈ part δ a, z = x ∨ z = y ∨ 0 < Lock.det (y-x) (z-x)) :
    StrictSide (region δ a b c e) x y := by
  intro z hz
  by_cases n : z ∈ part δ a
  · exact k z n
  obtain ⟨i,j,l⟩ := behind s hz n
  exact .inr (.inr (longEdge (strip s p).1 (strip s q).1 h i j l))

theorem run (s : Small δ) : Trail (StrictSide (region δ a b c e)) (part δ a)
    (turn (start δ b)) := by
  cases a with
  | none => exact ⟨corner s,trivial⟩
  | some t =>
    refine ⟨?_,?_,?_,corner s,trivial⟩
    all_goals
      apply profileEdge s (by simp [part]) (by simp [part])
      · cases t <;> norm_num [Narrow.side,Narrow.profile,Fin.reduceSub]
      intro z hz
      simp only [part,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | right; right; cases t <;>
          norm_num [Narrow.side,Narrow.profile,Fin.reduceSub,Lock.det] <;> linarith only [s.pos]

end VertexDecision.Universal.Regular
