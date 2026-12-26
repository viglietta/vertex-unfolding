import VertexDecision.PlateSurface

noncomputable section
namespace VertexDecision.StrictTree
open Flare Filter _root_.Topology

theorem disjoint_motion {V : Type} [Fintype V] {a b : V → Prop} {g h : ℝ → V → V2}
    (cg : ∀ v, ContinuousAt (fun t => g t v) 0)
    (ch : ∀ v, ContinuousAt (fun t => h t v) 0)
    (sep : Disjoint (convexHull ℝ (g 0 '' {i | a i})) (convexHull ℝ (h 0 '' {i | b i}))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      Disjoint (convexHull ℝ (g t '' {i | a i})) (convexHull ℝ (h t '' {i | b i})) := by
  classical
  obtain ⟨n,r,l,u⟩ := (gap_iff ((Set.toFinite _).image _) ((Set.toFinite _).image _)).mpr sep
  have cd : Continuous (dot2 n) := by unfold dot2; fun_prop
  have left (i : {v // a v}) : ∀ᶠ t : ℝ in 𝓝 0, dot2 n (g t i.val) < r :=
    (cd.continuousAt.comp (cg i.val)).tendsto.eventually
      (gt_mem_nhds (l _ ⟨i.val,i.property,rfl⟩))
  have right (i : {v // b v}) : ∀ᶠ t : ℝ in 𝓝 0, r < dot2 n (h t i.val) :=
    (cd.continuousAt.comp (ch i.val)).tendsto.eventually
      (lt_mem_nhds (u _ ⟨i.val,i.property,rfl⟩))
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_all.mpr left,eventually_all.mpr right] with t le re
  apply (gap_iff ((Set.toFinite _).image _) ((Set.toFinite _).image _)).mp
  refine ⟨n,r,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact le ⟨v,hv⟩
  rintro _ ⟨v,hv,rfl⟩
  exact re ⟨v,hv⟩

private theorem zero_pair {x y : V2} (h : sq2 (x-y) = 0) : x = y := by
  apply sub_eq_zero.mp
  unfold sq2 dot2 at h
  exact Prod.ext (show (x-y).1 = 0 by nlinarith [sq_nonneg (x-y).2])
    (show (x-y).2 = 0 by nlinarith [sq_nonneg (x-y).1])

private theorem variance (x y z : V2) (r s : ℝ) (h : r+s = 1) :
    sq2 (z - (r • x + s • y)) =
      r*sq2 (z-x) + s*sq2 (z-y) - r*s*sq2 (x-y) := by
  rw [show s = 1-r by linarith only [h]]
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

variable {f : V2 → V2} (iso : ∀ x y, sq2 (f x-f y) = sq2 (x-y))
include iso

theorem move_affine (x y : V2) (r s : ℝ) (h : r+s = 1) :
    f (r • x + s • y) = r • f x + s • f y := by
  apply zero_pair
  rw [variance _ _ _ _ _ h,iso,iso,iso,← variance _ _ _ _ _ h,sub_self]
  simp [sq2,dot2]

theorem move_hull (S : Set V2) : convexHull ℝ (f '' S) = f '' convexHull ℝ S := by
  apply Set.Subset.antisymm
  · apply convexHull_min (Set.image_mono (subset_convexHull ℝ S))
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ r s hr hs eq
    exact ⟨_,convex_convexHull ℝ S hx hy hr hs eq,move_affine iso _ _ _ _ eq⟩
  have sub : S ⊆ f ⁻¹' convexHull ℝ (f '' S) :=
    fun _ h => subset_convexHull _ _ (Set.mem_image_of_mem _ h)
  have cv : Convex ℝ (f ⁻¹' convexHull ℝ (f '' S)) := by
    intro x hx y hy r s hr hs eq
    rw [Set.mem_preimage,move_affine iso _ _ _ _ eq]
    exact convex_convexHull ℝ _ hx hy hr hs eq
  rintro _ ⟨x,hx,rfl⟩
  exact convexHull_min sub cv hx

theorem move_injective : Function.Injective f := by
  intro x y h
  apply zero_pair
  rw [← iso,h,sub_self]
  simp [sq2,dot2]

theorem move_inter {S T : Set V2} {p : V2} (hit : convexHull ℝ S ∩ convexHull ℝ T = {p}) :
    convexHull ℝ (f '' S) ∩ convexHull ℝ (f '' T) = {f p} := by
  rw [move_hull iso,move_hull iso,← Set.image_inter (move_injective iso),hit,Set.image_singleton]

theorem move_continuous : Continuous f := by
  have e : f = fun p : V2 =>
      (1/2 : ℝ) • ((2*p.1) • f (1,0) + (1-2*p.1) • f 0) +
      (1/2 : ℝ) • ((2*p.2) • f (0,1) + (1-2*p.2) • f 0) := by
    funext p
    rw [← move_affine iso _ _ _ _ (by ring),← move_affine iso _ _ _ _ (by ring),
      ← move_affine iso _ _ _ _ (by ring)]
    congr 1
    apply Prod.ext <;> simp
  rw [e]
  fun_prop

theorem move_pull {S : Set V2} {x : V2} (h : f x ∈ interior (f '' S)) : x ∈ interior S := by
  rw [mem_interior_iff_mem_nhds] at h ⊢
  have sub : f ⁻¹' (f '' S) ⊆ S := by
    rintro p ⟨q,hq,eq⟩
    rwa [← move_injective iso eq]
  exact mem_of_superset ((move_continuous iso).continuousAt.preimage_mem_nhds h) sub

theorem move_apart {S T : Set V2}
    (hit : Disjoint (interior (convexHull ℝ S)) (interior (convexHull ℝ T))) :
    Disjoint (interior (convexHull ℝ (f '' S))) (interior (convexHull ℝ (f '' T))) := by
  rw [move_hull iso,move_hull iso]
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,_,rfl⟩ := interior_subset hx
  exact Set.disjoint_left.mp hit (move_pull iso hx) (move_pull iso hy)

end VertexDecision.StrictTree
