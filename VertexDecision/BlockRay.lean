import VertexDecision.WallAngle

noncomputable section
namespace VertexDecision.Slice
open Flare Flare.Plane Cell Filter _root_.Topology
open scoped Classical

variable {I : Type} {Y : I → V2} {P Q : Set I} {a b u v : I}

theorem Meet.toward (h : Meet Y P Q) (hq : Proper Y Q) (ha : a ∈ P) (aa : a ∈ Q)
    (bb : b ∈ Q) {x : V2} (hx : x ∈ convexHull ℝ (Y '' P))
    (along : Along (Y a) (Y b) x) : b ∈ P := by
  by_contra bad
  obtain ⟨d,lo,hi,rfl⟩ := along
  obtain ⟨f,c,e⟩ := mask hq P
  have eq : Y a + d • (Y b - Y a) = (1-d) • Y a + d • Y b := by
    ext <;> simp <;> ring
  rw [eq] at hx
  have m := h _ hx (convex_convexHull _ _
    (subset_convexHull ℝ (Y '' Q) (show Y a ∈ Y '' Q from ⟨a,aa,rfl⟩)) (subset_convexHull ℝ (Y '' Q) (show Y b ∈ Y '' Q from ⟨b,bb,rfl⟩))
      (sub_pos.mpr hi).le lo.le (by ring))
  have endcase : 0 ≤ -f ((1-d) • Y a + d • Y b) := by
    apply (high _ (neg c) _ Set.univ _ m).1
    rintro _ ⟨i,⟨t,s⟩,rfl⟩
    exact ⟨by rw [e _ s,ite_eq_left t];simp,fun _ => Set.mem_univ _⟩
  rw [c _ _ _ _ (by ring),e _ aa,e _ bb,ite_eq_left ha,ite_eq_right bad] at endcase
  linarith

theorem Meet.ray (h : Meet Y {a,u,v} Q) (hq : Proper Y Q)
    (aa : a ∈ Q) (bb : b ∈ Q)
    (pos : 0 < turn (Y a) (Y u) (Y v)) (l : 0 ≤ turn (Y a) (Y u) (Y b))
    (r : turn (Y a) (Y v) (Y b) ≤ 0) : b ∈ ({a,u,v} : Set I) := by
  let step (d : ℝ) := Y a + d • (Y b - Y a)
  have c : Continuous (fun d => turn (Y u) (Y v) (step d)) := by
    unfold step turn det; fun_prop
  have init : 0 < turn (Y u) (Y v) (step 0) := by simpa [step] using (rotate _ _ _ ▸ pos)
  have small : ∀ᶠ d : ℝ in 𝓝 0, d < 1 := gt_mem_nhds zero_lt_one
  obtain ⟨d,hd,_,z,g⟩ := choose_small (⊤ : Subfield ℝ) ((keep_pos c init).and small)
  apply h.toward hq (by simp) aa bb (x := step d) _ ⟨d,hd,g,rfl⟩
  simp only [Set.image_insert_eq,Set.image_singleton]
  have e : turn (Y a) (Y u) (step d) = d*turn (Y a) (Y u) (Y b) := by
    simp [step,turn,det]; ring
  have k : turn (Y v) (Y a) (step d) = -d*turn (Y a) (Y v) (Y b) := by
    simp [step,turn,det]; ring
  exact expand3 pos (e.symm ▸ mul_nonneg hd.le l) z.le
    (k.symm ▸ mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hd.le) r)

end VertexDecision.Slice

namespace VertexDecision.Cap.Outline
open Flare Flare.Plane Slice Angle

variable {V T P : Type} (L : Outline V T P) (low : V → V2)
variable {L low} {s : Side T} {w : Option P}

theorem edge_jump (plan : L.LowMesh low) (orient : L.Oriented low)
    {b : V} {j : Side T} (a : L.base s ∈ L.block j) (m : b ∈ L.block j)
    (l : 0 < Cell.turn (L.atLow low s) (L.atLow low (turn s)) (low b))
    (n : L.base (prev s) ≠ b) :
    0 < Cell.turn (L.atLow low s) (L.atLow low (prev s)) (low b) := by
  by_contra! fail
  have k := (plan s j).ray ⟨_,_,_,rfl,(orient _).ne'⟩ a m (orient _) l.le fail
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at k
  rcases k with rfl|rfl|rfl
  · exact l.ne' (Slice.start _ _)
  · exact l.ne' (Slice.finish _ _)
  · exact n rfl

theorem reverse_jump (plan : L.LowMesh low) (orient : L.Oriented low)
    {b : V} {j : Side T} (a : L.base s ∈ L.block j) (m : b ∈ L.block j)
    (l : Cell.turn (L.atLow low s) (L.atLow low (prev s)) (low b) < 0)
    (n : L.base (turn s) ≠ b) :
    Cell.turn (L.atLow low s) (L.atLow low (turn s)) (low b) < 0 := by
  by_contra! fail
  have k := (plan s j).ray ⟨_,_,_,rfl,(orient _).ne'⟩ a m (orient _) fail l.le
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at k
  rcases k with rfl|rfl|rfl
  · exact l.ne (Slice.start _ _)
  · exact n rfl
  · exact l.ne (Slice.finish _ _)

end VertexDecision.Cap.Outline
