import VertexDecision.UniversalSweep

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

theorem reverse (u : Lock.det T.u T.v < 0)
    (e : StrictSide (embed T o 1 '' S) (embed T o 1 x) (embed T o 1 y)) :
    StrictSide S y x := by
  intro z hz
  rcases e _ (Set.mem_image_of_mem _ hz) with r|r|r
  · exact .inr (.inl (Fabric.unique zero_lt_one r))
  · exact .inl (Fabric.unique zero_lt_one r)
  right; right
  rw [Fabric.area,one_pow,one_mul] at r
  have t := neg_of_mul_pos_right r u.le
  simp only [Lock.det,Prod.fst_sub,Prod.snd_sub] at t ⊢
  linarith

theorem directed (T : Pose) (o x : V2) :
    dot2 T.v (embed T o 1 x) = dot2 T.v o + x.2 := by
  have e := Fabric.projection T o 1 T.v x 0
  have c : T.dual T.v = (0,1) := by
    apply Prod.ext
    · change dot2 T.v T.u = 0
      have h := T.axes.perp
      simp only [dot2] at h ⊢; linarith only [h]
    exact T.axes.second
  rw [c,sub_zero,one_mul,show embed T o 1 0 = o by simp [embed,Lock.place]] at e
  simp only [dot2,Prod.fst_sub,Prod.snd_sub] at e ⊢
  linarith

theorem first (s : Spans g w) (T : Pose) (o : V2) :
    Leads T.v (embed T o 1 (g 2)) (embed T o 1 '' Set.range g) := by
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩ e
  rw [directed,directed]
  exact add_lt_add_right ((s i).1 (by rintro rfl; contradiction)) _

theorem allowed (s : Strict g) (a : Spans g w) (T : Pose) (o : V2)
    (c : V2 → ℝ) (p : ∀ x, 0 < c x)
    (ok : ∀ i, w i ≤ min (c (embed T o 1 (g i))) (c (embed T o 1 (g (i+1)))))
    (x : V2) (hx : x ∈ embed T o 1 '' Set.range g)
    (y : V2) (hy : y ∈ embed T o 1 '' Set.range g)
    (e : StrictSide (embed T o 1 '' Set.range g) x y) :
    |dot2 T.v x-dot2 T.v y| < min (c x) (c y) := by
  obtain ⟨_,⟨i,rfl⟩,rfl⟩ := hx
  obtain ⟨_,⟨j,rfl⟩,rfl⟩ := hy
  have h := side s (fun i => (g i).2) (fun i => (a i).2) (fun i => c (embed T o 1 (g i)))
    (fun i => p _) ok
  rw [directed,directed,add_sub_add_left_eq_sub]
  have ne : Lock.det T.u T.v ≠ 0 := Lock.Plate.gram_det T.axes
  rcases lt_or_gt_of_ne ne with v|v
  · rw [abs_sub_comm,min_comm]
    exact h j i (reverse v e)
  exact h i j (preimage v e)

theorem fits {xs : List V2} (e : Lock.Plate.corners xs = embed T o 1 '' Set.range g)
    (s : Strict g) (a : Spans g w) (r : rational2 T.v)
    (wide : ExceedsWidth (body g) b) (positive : 0 < b)
    (c : V2 → ℝ) (p : ∀ x, 0 < c x)
    (ok : ∀ i, w i ≤ min (c (embed T o 1 (g i))) (c (embed T o 1 (g (i+1))))) :
    Lens.Fits xs 1 b c T.v := by
  unfold Lens.Fits
  rw [e]
  have u := Fabric.width zero_lt_one T o (unsaturate wide)
  rw [one_mul] at u
  exact ⟨r,T.axes.second,zero_lt_one,⟨b,positive,u,by simp⟩,positive,allowed s a _ _ c p ok⟩

end VertexDecision.Universal.Sweep
