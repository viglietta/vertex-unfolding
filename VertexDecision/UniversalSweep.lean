import VertexDecision.UniversalBeamExact
import VertexDecision.UniversalBraceLip

noncomputable section
namespace VertexDecision.Universal.Sweep
open Flare Ten.End Ten.World
open Lock.Plate (StrictSide)
open Trace.Build (Leads)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false

variable {m : ℕ} [NeZero m] {g : Fin m → V2} {w : Fin m → ℝ}
    {b : ℝ} {T : Pose} {o : V2} {S : Set V2} {x y : V2}

theorem unsaturate (h : ExceedsWidth (convexHull ℝ S) b) : ExceedsWidth S b := by
  intro v n
  obtain ⟨x,hx,y,hy,a⟩ := h v n
  by_contra! e
  have t (z : V2) (hz : z ∈ S) : dot2 v x ≤ b + dot2 v z := by
    apply UniversalWrite.hull_bound _ hx
    intro q hq
    have r := e q hq z hz
    simp only [dot2,Prod.fst_sub,Prod.snd_sub] at r ⊢
    linarith
  have r : dot2 (-v) y ≤ b - dot2 v x := by
    apply UniversalWrite.hull_bound _ hy
    intro z hz
    have c := t z hz
    simp only [dot2,Prod.fst_neg,Prod.snd_neg] at c ⊢
    linarith
  simp only [dot2,Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub] at r a
  linarith

theorem step (s : Strict g) (i j : Fin m) (e : StrictSide (Set.range g) (g i) (g j)) :
    i = j ∨ i+1 = j := by
  by_contra! r
  have p := s.turns i j r.1 r.2
  rcases e _ (Set.mem_range_self (i+1)) with a|a|a
  · rw [a,sub_self] at p
    simp [Plane.det] at p
  · exact r.2 (s.injective a)
  change 0 < Plane.det _ _ at a
  simp only [Plane.det] at p a
  linarith

theorem side (s : Strict g) (v : Fin m → ℝ)
    (a : ∀ i, |v i-v (i+1)| < w i) (c : Fin m → ℝ)
    (p : ∀ i, 0 < c i) (ok : ∀ i, w i ≤ min (c i) (c (i+1))) (i j : Fin m)
    (e : StrictSide (Set.range g) (g i) (g j)) :
    |v i-v j| < min (c i) (c j) := by
  rcases step s _ _ e with rfl|rfl
  · simpa using p i
  exact (a i).trans_le (ok i)

theorem preimage (u : 0 < Lock.det T.u T.v)
    (e : StrictSide (embed T o 1 '' S) (embed T o 1 x) (embed T o 1 y)) :
    StrictSide S x y := by
  intro z hz
  rcases e _ (Set.mem_image_of_mem _ hz) with r|r|r
  · exact .inl (Fabric.unique zero_lt_one r)
  · exact .inr (.inl (Fabric.unique zero_lt_one r))
  right; right
  rw [Fabric.area] at r
  exact pos_of_mul_pos_right r (by positivity)

end VertexDecision.Universal.Sweep
