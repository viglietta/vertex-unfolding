import VertexDecision.UniversalRegularEdges

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

variable {δ : ℝ} {a b c e : Option Bool} {x y z : V2}

theorem forward (p : StrictSide (region δ b c e a) x y) :
    StrictSide (region δ a b c e) (turn x) (turn y) := by
  intro u hu
  obtain ⟨z,hz,rfl⟩ := unturn hu
  rcases p z hz with rfl|rfl|k
  · exact .inl rfl
  · exact .inr (.inl rfl)
  right; right
  rw [show Lock.det (turn y - turn x) (turn z - turn x) =
    Lock.det (y-x) (z-x) by simp [turn,Lock.det]; ring]
  exact k

theorem wrap (s : Small δ) : Trail (StrictSide (region δ a b c e))
    (tile δ a b c e) (start δ a) := by
  let S := StrictSide (region δ a b c e)
  have edge1 : Trail S ((part δ b).map turn) (turn (turn (start δ c))) :=
    Trail.map turn (fun _ _ => forward) (run s)
  have edge2 : Trail S ((part δ c).map (turn ∘ turn)) (turn (turn (turn (start δ e)))) :=
    Trail.map (turn ∘ turn) (fun _ _ h => forward (forward h)) (run s)
  have edge3 : Trail S ((part δ e).map (turn ∘ turn ∘ turn)) (start δ a) := by
    rw [← fourth (start δ a)]
    exact Trail.map (turn ∘ turn ∘ turn) (fun _ _ h => forward (forward (forward h))) (run s)
  have h : ∀ (f : V2 → V2) (i : Mode) (l : List V2),
      ((part δ i).map f ++ l).head? = some (f (start δ i)) := by
    intro f i l
    cases i <;> rfl
  exact (run s).join (h turn b _) (edge1.join (h (turn ∘ turn) c _)
    (edge2.join (by simpa using h (turn ∘ turn ∘ turn) e []) edge3))

theorem width : ExceedsWidth (region δ a b c e) 1 := by
  intro v h
  by_contra! bad
  have p := marked δ a b c e
  have q := rotate (marked δ b c e a)
  have r := rotate (rotate (marked δ c e a b))
  have t := rotate (rotate (rotate (marked δ e a b c)))
  have g := bad _ q _ t
  have i := bad _ t _ q
  have j := bad _ r _ p
  have k := bad _ p _ r
  norm_num [turn,pin,dot2] at g i j k
  have u := mul_nonneg (show 0 ≤ 4/7-v.1 by linarith) (show 0 ≤ 4/7+v.1 by linarith)
  have w := mul_nonneg (show 0 ≤ 4/7-v.2 by linarith) (show 0 ≤ 4/7+v.2 by linarith)
  unfold sq2 dot2 at h
  linarith only [u,w,h]

theorem convex (s : Small δ) : Perimeter (tile δ a b c e) := by
  refine ⟨Lock.Plate.wide_three (width (δ:=δ) (a:=a) (b:=b) (c:=c) (e:=e)) zero_lt_one,
    start δ a,?_,wrap s⟩
  cases a <;> rfl

end VertexDecision.Universal.Regular
