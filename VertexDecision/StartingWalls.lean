import VertexDecision.JoinWings

noncomputable section
namespace VertexDecision.Cap.WallLine
open Flare Branches DiskSection Links

variable {U E : Type} {s : E} {walls : Shell.Core U E → V3 → Prop}
    {pin : End E → V3} {t M B R : ℝ} {a : U} {p : V3} {o : V2}

theorem area_bound {x y o : V2} (b : 0 ≤ B) (l : 0 ≤ R) (g : 8*(B+R) ≤ t)
    (small : sq2 (x-o) ≤ 2*B^2+R^2) (size : sq2 (y-o) ≤ R^2) :
    sq2 (x-y) ≤ (DiskArms.scale t/2)^2 := by
  have w : sq2 (x-y) ≤ 2*sq2 (x-o)+2*sq2 (y-o) := by
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub]
    linarith [sq_nonneg (x.1+y.1-2*o.1),sq_nonneg (x.2+y.2-2*o.2)]
  have v := pow_le_pow_left₀ (by positivity) g 2
  unfold DiskArms.scale
  linarith [mul_nonneg b l,sq_nonneg B,sq_nonneg R]

theorem begin_at (a : U) (p : V3) (o : V2) (b : 0 ≤ B) (l : 0 ≤ R)
    (g : 8*(B+R) ≤ t) (m : 0 < M)
    (d : Development (fun u => walls (.inl u)))
    (board : Foothold (Branches.initial walls s) a p o B d)
    (across : ∀ u x, walls (.inl u) x → |(d.place u x).1-o.1| ≤ B)
    (arms : ∀ i, ∃ f, Wing (Branches.initial walls s (.inr i)) p (pin (s,i)) i o B f)
    (short : ∀ i x, Branches.initial walls s (.inr i) x → sq3 (x-p) ≤ R^2) :
    Starting s walls pin t M := by
  choose f z using arms
  obtain ⟨D,c,h⟩ := join_wings board z
  have j := join_support board z D h
  have low (i : Bool) (x : V3) (e : Branches.initial walls s (.inr i) x) :
      sq2 (D.place (.inr i) x-o) ≤ R^2 := by
    rw [h,Sum.elim_inr,← (z i).origin,(z i).metric x p e (z i).foot]
    exact short i x e
  refine ⟨D,c,⟨_,_,j false,j true,?_,?_⟩,?_⟩
  · norm_num [polarity,dot2]
  · norm_num [polarity,dot2,Plane.det,DiskArms.tilt]
    <;> positivity
  · intro i x e
    apply area_bound b l g _ (low true _ (z true).tip)
    cases i with
    | inl u =>
      rw [h,Sum.elim_inl]
      have h₁ := (sq_le_sq₀ (abs_nonneg _) b).mpr (across u x e)
      have h₂ := (sq_le_sq₀ (abs_nonneg _) b).mpr (board.bound u x e)
      rw [sq_abs] at h₁ h₂
      simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub]
      linarith [sq_nonneg R]
    | inr i => exact (low i x e).trans (le_add_of_nonneg_left (by positivity))

end VertexDecision.Cap.WallLine
