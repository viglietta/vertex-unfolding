import VertexDecision.UniversalDecorWired
import VertexDecision.UniversalStockPose
import VertexDecision.Reframe

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Trace.Build Ten.World Tilt
open Lock.Plate (Perimeter)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

theorem extend {xs : List V2} (h : Perimeter xs) {g : V2 → V2}
    (u : Lock.Rigid (Lock.Plate.corners xs) g) :
    ∃ X : Pose, ∀ x ∈ Lock.Plate.corners xs, X.view x = g x := by
  obtain ⟨z,hz,_⟩ := h.rich 0 0
  obtain ⟨p,_,hp,r⟩ := h.next_exists hz
  obtain ⟨q,hq,d,e⟩ := h.rich z p
  let f (x : V2) := g (x+z)
  let S := {x : V2 | x+z ∈ Lock.Plate.corners xs}
  have s : Lock.Rigid S f := by
    intro x hx y hy
    simpa [f] using u _ hx _ hy
  have i (x : V2) (hx : x ∈ Lock.Plate.corners xs) : x-z ∈ S := by simpa [S]
  have a := ((r q hq).resolve_left d).resolve_left e
  obtain ⟨l,b,t,k⟩ := Lock.orientation s (by simpa [S]) (i p hp) (i q hq) a.ne'
  refine ⟨⟨f 0 - Lock.place l b z,l,b,t⟩,fun x hx => ?_⟩
  have w := k (x-z) (i x hx)
  rw [show f (x-z) = g x by simp [f]] at w
  rw [w]
  ext <;> simp [Pose.view,Lock.place] <;> ring

theorem onScale {xs : List V2} (h : Perimeter xs) {g : V2 → V2} {s : ℝ}
    (pos : 0 < s) (u : ∀ x ∈ Lock.Plate.corners xs, ∀ y ∈ Lock.Plate.corners xs,
      sq2 (g x - g y) = s^2 * sq2 (x-y)) :
    ∃ X : Pose, ∀ x ∈ Lock.Plate.corners xs, g x = s • X.view x := by
  have r : Lock.Rigid (Lock.Plate.corners xs) (fun x => s⁻¹ • g x) := by
    intro x hx y hy
    have e := u x hx y hy
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at e
    simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    field_simp
    linarith only [e]
  obtain ⟨X,k⟩ := extend h r
  exact ⟨X,fun x hx => by rw [k x hx,smul_inv_smul₀ pos.ne']⟩

theorem thin {A B S T : Set V2} {s : ℝ} (pos : 0 < s)
    (a : ∀ x ∈ A, s • x ∈ convexHull ℝ S)
    (b : ∀ y ∈ B, s • y ∈ convexHull ℝ T) (q : Apart S T) :
    Disjoint (interior (convexHull ℝ A)) (interior (convexHull ℝ B)) := by
  have sub (C R : Set V2) (t : ∀ z ∈ C, s • z ∈ convexHull ℝ R) :
      convexHull ℝ C ⊆ convexHull ℝ (zoom s⁻¹ '' R) := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    have d : Convex ℝ ((zoom s⁻¹) ⁻¹' convexHull ℝ (zoom s⁻¹ '' R)) := by
      intro x hx y hy i j hi hj e
      have eq : zoom s⁻¹ (i • x + j • y) = i • zoom s⁻¹ x + j • zoom s⁻¹ y := by
        simp only [zoom,smul_add,smul_comm s⁻¹ i,smul_comm s⁻¹ j]
      rw [Set.mem_preimage,eq]
      exact convex_convexHull ℝ _ hx hy hi hj e
    have c := convexHull_min (s:=R)
      (Set.image_subset_iff.mp (subset_convexHull ℝ (zoom s⁻¹ '' R))) d
    intro z hz
    have f := c (t z hz)
    rw [Set.mem_preimage,zoom,inv_smul_smul₀ pos.ne'] at f
    exact f
  exact ((separation_iff _ _).mpr (zoom_apart (inv_pos.mpr pos) q)).mono
    (interior_mono (sub A S a)) (interior_mono (sub B T b))

end VertexDecision.Universal.Decor
