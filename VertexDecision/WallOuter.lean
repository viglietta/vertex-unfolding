import VertexDecision.WallWing

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Flare.Plane Slice

variable {V T P : Type} (L : Outline V T P) (special : P) (low : V → V2)
variable (mouth : Bool → P → Bool → V2)

def samples (w : Option P) : Set V2 :=
  {z | ∃ b p i, host special b p = w ∧ mouth b p i = z}

def beyondSide (w : Option P) (x : V2) :=
  Outside (low (L.startAt w)) (low (L.endAt w)) (samples special mouth w) x

variable {L special low mouth} {w d : Option P} {x : V2}
variable (spread : L.Spread special low mouth)

private theorem dot_sub (n x a : V2) : dot2 n (x-a) = dot2 n x-dot2 n a := by
  simp [dot2]; ring

include spread in
theorem Spread.gap (o : L.beyondSide special low mouth w x)
    (e : L.succ d = w) (other : L.beyondSide special low mouth d x) :
    False := by
  obtain ⟨n,p,q,k⟩ := spread w
  obtain ⟨a,b⟩ := k d e
  have pos := Outside.test o n (dot2 n (low (L.startAt w))) le_rfl
    (sub_pos.mp ((dot_sub _ _ _).symm ▸ p)).le (.inr (sub_pos.mp ((dot_sub _ _ _).symm ▸ p)))
    (by
      rintro _ ⟨u,y,i,eq,rfl⟩
      apply sub_pos.mp; rw [← dot_sub]; exact q u y i eq)
  have neg := Outside.neg other (n := n) (c := dot2 n (low (L.startAt w)))
    (by apply le_of_lt; apply sub_neg.mp; rw [← dot_sub]; exact a)
    (by rw [endAt,L.follow,e,startAt])
    (.inl (by apply sub_neg.mp; rw [← dot_sub]; exact a))
    (by rintro _ ⟨u,y,i,eq,rfl⟩;apply sub_neg.mp; rw [← dot_sub]; exact b u y i eq)
  exact lt_asymm pos neg

variable {s : Side T}

theorem low_angles (y : x ∈ convexHull ℝ (low '' L.block s)) (o : L.Oriented low) :
    0 ≤ Cell.turn (L.atLow low s) (L.atLow low (turn s)) x ∧
    0 ≤ Cell.turn (L.atLow low s) x (L.atLow low (prev s)) := by
  refine ⟨test3 y (Slice.start _ _).ge (Slice.finish _ _).ge (o _).le,?_⟩
  rw [Cell.rotate,Cell.rotate]
  exact test3 y (Slice.finish _ _).ge (by rw [Cell.rotate];exact (o _).le) (Slice.start _ _).ge

include spread in
theorem Spread.avoid_start [Finite T] (mesh : L.LowMesh low)
    (o : L.Oriented low) (simple : L.Simple) (out : L.beyondSide special low mouth w x)
    (inset : x ∈ convexHull ℝ (low '' L.block s)) (m : L.startAt w ∈ L.block s) : False := by
  obtain ⟨n,p,q,k⟩ := spread w
  have f := corner_fan (w := w) mesh o simple p (fun d e => (k d e).1)
  have pos : dot2 n (low (L.startAt w)) < dot2 n (low (L.endAt w)) := by
    apply sub_pos.mp; rw [← dot_sub]; exact p
  have high := Outside.test out n _ le_rfl pos.le (.inr pos)
    (by
      rintro _ ⟨u,y,i,eq,rfl⟩
      apply sub_pos.mp; rw [← dot_sub]; exact q u y i eq)
  rw [L.block_range] at m
  obtain ⟨i,e⟩ := m
  let j : L.Star (L.startAt w) := ⟨(i,s.2),e⟩
  rw [same_block (s := s) (j := j.val) rfl] at inset
  have angles := low_angles inset o
  unfold atLow at angles
  rw [j.property] at angles
  refine f.exterior j (x := x-low (L.startAt w)) angles.1 angles.2 ?_ ?_
  · change 0 < Cell.turn (low (L.startAt w)) x (low (L.endAt w))
    rw [Slice.reverse,neg_pos]; exact out.side
  · rw [dot_sub];exact sub_pos.mpr high

include spread in
theorem Spread.avoid_end [Finite T] (mesh : L.LowMesh low)
    (o : L.Oriented low) (simple : L.Simple) (out : L.beyondSide special low mouth w x)
    (inset : x ∈ convexHull ℝ (low '' L.block s)) (m : L.endAt w ∈ L.block s) : False := by
  obtain ⟨n,p,_,k⟩ := spread (L.succ w)
  obtain ⟨a,b⟩ := k w rfl
  have nege (y : V2) : dot2 (-n) y = -dot2 n y := by simp [dot2];ring
  have plus : 0 < dot2 (-n) (low (L.startAt w) - low (L.endAt w)) := by
    rw [nege,endAt,L.follow,neg_pos];exact a
  have f := corner_reverse (w := w) mesh o simple plus (by
    rw [nege,endAt,endAt,L.follow w,neg_lt_zero];exact p)
  have pos : dot2 (-n) (low (L.endAt w)) < dot2 (-n) (low (L.startAt w)) := by
    apply sub_pos.mp; rw [← dot_sub]; exact plus
  have high := Outside.test out (-n) _ pos.le le_rfl (.inl pos)
    (by
      rintro _ ⟨u,y,i,eq,rfl⟩
      apply sub_pos.mp; rw [← dot_sub,nege,endAt,L.follow,neg_pos]; exact b u y i eq)
  rw [L.block_range] at m
  obtain ⟨i,e⟩ := m
  let j : L.Star (L.endAt w) := ⟨(i,s.2),e⟩
  rw [same_block (s := s) (j := j.val) rfl] at inset
  have angles := low_angles inset o
  unfold atLow at angles
  rw [j.property] at angles
  refine f.exterior j (x := x-low (L.endAt w)) angles.2 angles.1 ?_ ?_
  · change 0 < Cell.turn (low (L.endAt w)) (low (L.startAt w)) x
    rw [Cell.rotate,Slice.reverse,neg_pos]; exact out.side
  · rw [dot_sub];exact sub_pos.mpr high

end VertexDecision.Cap.Outline
