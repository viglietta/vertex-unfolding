import VertexDecision.WallAnchors

noncomputable section
namespace VertexDecision.Cap
open Flare Plane Cell Filter _root_.Topology

namespace Pins
open Plates WallLine

variable {U K R : Type} (A : Pins U K R)

def fence (X : A.Bottom → V2) (pos : A.Bottom → V3) (Y : Belt R → V2)
    (H : ℝ) (w : Belt R) :=
  fitted (Y w) (Y (A.plates.march w)) (X (A.plates.ground w)) H (pos (A.plates.ground w)).2.2

variable {A} {X : A.Bottom → V2} {pos : A.Bottom → V3}
variable {H l ε : ℝ} {P Y : Belt R → V2}

theorem Neat.transitions (h : A.Neat X Y ε) (v : Belt R) (k : v.2 ≠ 0) :
    0 < Cell.turn (X (A.plates.ground v)) (Y v) (Y (A.plates.march v)) := by
  rcases v with ⟨x,i⟩
  rcases phases i with rfl|rfl|rfl|rfl
  · exact (k rfl).elim
  · exact h.around (x,1) _ rfl
  · exact h.around (x,2) _ rfl
  · have j := h.around (x,3) _ rfl
    change 0 < Cell.turn (X (A.point (A.along x))) (Y (x,3))
      (Y (A.plates.along (A.plates.twin x),0)) at j
    rw [A.plates.next_twin] at j
    exact j

theorem Neat.mount (h : A.Neat X (A.pick X pos H l P) ε) (s : A.SpanX X)
    (p : 0 < l) (t : ∀ b, (pos b).2.2 < H) (v : Belt R) :
    Mounted (A.fence X pos (A.pick X pos H l P) H v) (X (A.plates.ground v))
      (X (A.plates.ground (A.plates.march v))) (pos (A.plates.ground v)).2.2
      (pos (A.plates.ground (A.plates.march v))).2.2 := by
  by_cases k : v.2 = 0
  · obtain ⟨x,i⟩ := v
    change i = 0 at k
    subst i
    exact mounted_edge (s x) p (t _) (t _) (P (x,0)).1 (P (x,1)).1 (h.trim x)
  · have eq : A.plates.ground v = A.plates.ground (A.plates.march v) :=
      not_not.mp (fun n => k ((A.plates.phase v).mp n))
    rw [← eq]
    exact mounted_corner (t _) (h.transitions v k)

theorem Neat.fence_plan (h : A.Neat X (A.pick X pos H l P) ε) (s : A.SpanX X)
    (p : 0 < l) (t : ∀ b, (pos b).2.2 < H) (v : Belt R)
    {d : ℝ} (scale : ∀ b, (pos b).1 = (X b).1 ∧ (pos b).2.1 = d * (X b).2) :
    let C := A.fence X pos (A.pick X pos H l P) H v
    ∀ b, Walls.feet A.plates.march A.plates.ground v b →
    C.position d (C.chart (X b) (pos b).2.2) = pos b := by
  intro C b f
  have j := h.mount s p t v
  have e : C.plan (C.chart (X b) (pos b).2.2) = X b := by
    rcases f with rfl|rfl
    · exact j.fromA
    · exact j.fromB
  rw [Frame.position,e]
  apply Prod.ext (scale b).1.symm
  exact Prod.ext (scale b).2.symm (sub_sub_cancel _ _)

theorem lofty [Fintype R] (Z : ℝ → A.Bottom → V3)
    (c : ∀ b, ContinuousAt (fun d => Z d b) 0) :
    ∃ H : ℝ, ScalarQ H ∧ ∀ᶠ d in 𝓝 (0:ℝ), ∀ b, (Z d b).2.2 + 1 < H := by
  classical
  let : Fintype A.Bottom := Fintype.ofSurjective _ A.point_onto
  have big : ∀ᶠ H : ℝ in atTop, ∀ b, (Z 0 b).2.2 + 1 < H :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  obtain ⟨H,q,p⟩ := rational_eventually big
  exact ⟨H,q,eventually_all.mpr fun b =>
    ((c b).snd.snd.add continuousAt_const).eventually (gt_mem_nhds (p b))⟩

end Pins
end VertexDecision.Cap
