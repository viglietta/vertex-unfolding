import VertexDecision.UniversalAwningBase

noncomputable section
namespace VertexDecision.Universal.Awning
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Wire (Sheet route)
open VertexDecision.Universal.Lattice (unit read)
open VertexDecision.Universal.Distance (Block Rail Box)
open Ten.World (Pose)
open Ten.Opening (Roof)
open scoped Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {v w : Distance.Block Q} {e f : Rail u h Q}
    {x : XY} {p q : Pt} {i k : Sheet u h Q}

open Ten.Opening
open Branches

variable {A B : Set V2} {o : V2} {T : Pose} {r s : ℝ}

theorem hull (S : Set V2) (T : Pose) (o : V2) (r : ℝ) :
    convexHull ℝ (embed T o r '' S) = embed T o r '' convexHull ℝ S := by
  have cv : Convex ℝ (embed T o r '' convexHull ℝ S) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ b c hb hc w
    refine ⟨_,convex_convexHull ℝ S hx hy hb hc w,?_⟩
    rw [show c = 1-b by linarith]
    ext <;> simp [embed,Lock.place] <;> ring
  refine Set.Subset.antisymm (convexHull_min (Set.image_mono (subset_convexHull ℝ S)) cv) ?_
  rintro _ ⟨z,k,rfl⟩
  exact convexHull_min (show S ⊆ {w | embed T o r w ∈ convexHull ℝ (embed T o r '' S)} from
    fun _ b => subset_convexHull ℝ _ (Set.mem_image_of_mem _ b))
    (Fabric.pull (convex_convexHull _ _) _ _ _) k

theorem pins (a : 0 < r) (T : Pose) (o : V2) {z : V2}
    (j : convexHull ℝ A ∩ convexHull ℝ B = {z}) :
    convexHull ℝ (embed T o r '' A) ∩ convexHull ℝ (embed T o r '' B) = {embed T o r z} := by
  rw [hull,hull,← Set.image_inter (Fabric.unique a),j,Set.image_singleton]

theorem clear (a : 0 < r) (T : Pose) (o : V2)
    (j : Disjoint (convexHull ℝ A) (convexHull ℝ B)) :
    Disjoint (convexHull ℝ (embed T o r '' A)) (convexHull ℝ (embed T o r '' B)) := by
  rw [hull,hull]
  exact Set.disjoint_image_of_injective (Fabric.unique a) j

theorem restore (a : 0 < r) (T : Pose) (o : V2) (A : Set V2) :
    embed T o r '' (embed T o r ⁻¹' A) = A :=
  Set.image_preimage_eq_of_subset (fun z _ => ⟨_,Fabric.restore a z⟩)

theorem exact_contact (big : 40000 ≤ r)
    (j : Roof r (embed T o (Fabric.factor r) ⁻¹' A)) :
    convexHull ℝ (embed T o (Fabric.factor r) '' Ten.Opening.center r) ∩ convexHull ℝ A = {o} := by
  obtain ⟨z,g⟩ := center_low big
  have l := single (0,-1) z j.atPin g (by
    intro x k
    have p : 0 ≤ 11/20/r * |x.1| := by
      have w : 0 < r := by linarith
      positivity
    simpa [dot2] using p.trans (j.inner _ k))
  have t := pins (Fabric.factor_pos big) T o l
  rw [restore (Fabric.factor_pos big)] at t
  simpa [embed,Lock.place] using t

theorem opened (big : 40000 ≤ r)
    (j : Roof r (embed T o (Fabric.factor r) ⁻¹' A))
    {d : ℕ} {a : ℕ → Turn} {δ : ℝ} (ok : Allowed d r a δ)
    {t : Turn} (b : Retreat.near δ t) :
    let f := embed T o (Fabric.factor r)
    let Y := f '' (t.act '' (f ⁻¹' A))
    convexHull ℝ (f '' Ten.Opening.center r) ∩ convexHull ℝ Y = {o} ∧
    ∀ w j' i, i ≤ d+2 → Disjoint (convexHull ℝ (f '' copy d r a w j' i)) (convexHull ℝ Y) := by
  intro f Y
  constructor
  · have v := pins (Fabric.factor_pos big) T o (ok.base_pin j b)
    rw [show embed T o (Fabric.factor r) 0 = o by simp [embed,Lock.place]] at v
    exact v
  intro w j' i k
  have v := ok.remote j b w false j' k
  simp only [Ten.Opening.dock,Ten.Opening.side,Bool.false_eq_true,ite_false,Set.image_id] at v
  exact clear (Fabric.factor_pos big) T o v

end VertexDecision.Universal.Awning

