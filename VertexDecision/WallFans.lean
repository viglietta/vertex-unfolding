import VertexDecision.BlockRay
import VertexDecision.SlotBatch

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Flare.Plane Slice Angle

variable {V T P : Type} (L : Outline V T P) (low : V → V2)
abbrev Star (a : V) := {s : Side T // L.base s = a}

def outgoing (a : V) (s : L.Star a) := L.atLow low (turn s.val) - low a
def incoming (a : V) (s : L.Star a) := L.atLow low (prev s.val) - low a

def startAt (w : Option P) := L.base (L.wall w)
def endAt (w : Option P) := L.base (turn (L.wall w))

variable {L low} {w : Option P} {n : V2}

theorem next_end {s : Side T} (e : L.mate s ≠ s) :
    L.base (turn (L.mate s)) = L.base s :=
  Sum.inl.inj (reverse_end e)

theorem corner_fan (mesh : L.LowMesh low) (o : L.Oriented low) (simple : L.Simple)
    (b : 0 < dot2 n (low (L.endAt w) - low (L.startAt w)))
    (j : ∀ d, L.succ d = w → dot2 n (low (L.startAt d) - low (L.startAt w)) < 0) :
    Angle.Fan false n (low (L.endAt w)-low (L.startAt w))
      (L.outgoing low (L.startAt w)) (L.incoming low (L.startAt w)) := by
  refine ⟨b,?_,?_,?_⟩
  · rintro ⟨s,e⟩
    change 0 < Cell.turn (low (L.startAt w)) (L.atLow low (turn s)) (L.atLow low (prev s))
    rw [← e]
    exact o _
  · rintro ⟨s,e⟩ p
    change 0 < Cell.turn (low (L.startAt w)) (L.atLow low (turn s)) (low (L.endAt w)) at p
    change 0 < Cell.turn (low (L.startAt w)) (L.atLow low (prev s)) (low (L.endAt w))
    rw [← e] at p ⊢
    refine edge_jump mesh o (j := L.wall w) ?_ (by simp [endAt,block]) p ?_
    · rw [e]; simp [startAt,block]
    intro g
    have reverse := simple.opposite (L.wall w) (prev s) (by rw [turn_prev];exact e.symm) g.symm
    rw [L.anchored] at reverse
    have contra := (L.block_ne s).2.1
    exact contra (e.trans (congrArg L.base reverse))
  · rintro ⟨s,e⟩ ht
    change 0 < dot2 n (low (L.base (prev s))-low (L.startAt w)) at ht
    by_cases fix : L.mate (prev s) = prev s
    · obtain ⟨d,hd⟩ := (L.fixed _).mp fix
      have same : L.succ d = w := by
        apply L.unique
        change L.base (L.wall (L.succ d)) = L.startAt w
        rw [← L.follow,hd,turn_prev,e]
      have bad := j d same
      unfold startAt at bad
      rw [hd] at bad
      exact (lt_asymm bad ht).elim
    have k : L.base (L.mate (prev s)) = L.startAt w := by
      rw [L.ends _ fix,turn_prev,e]
    exact ⟨⟨_,k⟩,by simp [outgoing,incoming,atLow,next_end fix]⟩

theorem corner_reverse (mesh : L.LowMesh low) (o : L.Oriented low) (simple : L.Simple)
    (b : 0 < dot2 n (low (L.startAt w) - low (L.endAt w)))
    (j : dot2 n (low (L.endAt (L.succ w)) - low (L.endAt w)) < 0) :
    Angle.Fan true n (low (L.startAt w)-low (L.endAt w))
      (L.incoming low (L.endAt w)) (L.outgoing low (L.endAt w)) := by
  refine ⟨b,?_,?_,?_⟩
  · rintro ⟨s,e⟩
    change 0 < Cell.turn (low (L.endAt w)) (L.atLow low (turn s)) (L.atLow low (prev s))
    rw [← e]
    exact o _
  · rintro ⟨s,e⟩ p
    change 0 < Cell.turn (low (L.endAt w)) (low (L.startAt w)) (L.atLow low (prev s)) at p
    change 0 < Cell.turn (low (L.endAt w)) (low (L.startAt w)) (L.atLow low (turn s))
    rw [← e,Slice.reverse,neg_pos] at p ⊢
    refine reverse_jump mesh o (j := L.wall w) ?_ (by simp [startAt,block]) p ?_
    · rw [e]; simp [endAt,block]
    intro g
    have reverse := simple.opposite (L.wall w) s g.symm e.symm
    rw [L.anchored] at reverse
    exact (L.block_ne s).1 (e.trans (by unfold endAt;rw [reverse]))
  · rintro ⟨s,e⟩ ht
    change 0 < dot2 n (low (L.base (turn s))-low (L.endAt w)) at ht
    by_cases fix : L.mate s = s
    · obtain ⟨d,hd⟩ := (L.fixed _).mp fix
      have same : L.succ w = d := by
        apply L.unique
        change L.base (L.wall (L.succ w)) = L.base (L.wall d)
        rw [← L.follow,hd,e]
        rfl
      have eq : L.endAt (L.succ w) = L.base (turn s) := by rw [same,endAt,hd]
      rw [eq] at j
      exact (lt_asymm j ht).elim
    let t := turn (L.mate s)
    have k : L.base t = L.endAt w := (next_end fix).trans e
    exact ⟨⟨t,k⟩,by simp [outgoing,incoming,atLow,t,L.ends s fix]⟩

end VertexDecision.Cap.Outline
