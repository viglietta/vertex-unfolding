import VertexDecision.UniversalDistanceBox
import VertexDecision.UniversalLatticeCover

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (At read)
open Ten.Contact (compareCore rear)
variable {p₀ : XY} {v w : V2} {h k : ℝ}

def samples (u : ℤ) (ps : List XY) := read u '' {p | p ∈ ps}

theorem samples_box {ps : List XY}
    (bound : ∀ p ∈ ps, dist (read u p) x ≤ r) : Box x r (samples u ps) := by
  rintro _ ⟨p,hp,rfl⟩
  exact bound p hp

theorem local_line (a : Slide.Axes v w) (tilt : |k| ≤ 1) (step : |h| ≤ 1)
    (l : y ∈ compareCore k h x v w) : dist y x ≤ 4 := by
  have u := unit_component a.1
  have t := unit_component a.2
  have s₁ := (abs_mul k w.1).trans_le (mul_le_mul tilt t.1 (abs_nonneg _) zero_le_one)
  have s₂ := (abs_mul k w.2).trans_le (mul_le_mul tilt t.2 (abs_nonneg _) zero_le_one)
  have r₁ := (abs_mul h w.1).trans_le (mul_le_mul step t.1 (abs_nonneg _) zero_le_one)
  have r₂ := (abs_mul h w.2).trans_le (mul_le_mul step t.2 (abs_nonneg _) zero_le_one)
  simp only [abs_le] at u t s₁ s₂ r₁ r₂
  simp only [compareCore,List.mem_cons,List.not_mem_nil,or_false] at l
  rw [← near_iff]
  rcases l with rfl|rfl|rfl|rfl <;>
    simp [Slide.Near,abs_le,rear,-abs_mul] <;>
    repeat' apply And.intro
  all_goals linarith only [u,t,s₁,s₂,r₁,r₂]

theorem axial (a : Slide.Axes v w) (step : |h| ≤ 1) :
    dist (x-h • w) x ≤ 1 := by
  have y := unit_component a.2
  rw [← near_iff,sub_right_comm,sub_self,zero_sub]
  simp [Slide.Near,abs_mul]
  exact ⟨(mul_le_mul step y.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _),
    (mul_le_mul step y.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem panel_box (hu : 10^9 ≤ u) (z : Slot) (i : Fin 8) (t : Build.Test) (b : Bool) :
    Box (focus z i) 5 (samples u ((Lattice.panel u z i t).data.corners b)) := by
  have pos := Lattice.positive hu
  obtain ⟨l,r⟩ := Lattice.panel_exact pos z i t
  have e := Lattice.incline_bound i t
  have a := Ten.Contact.panel_axes z i
  apply samples_box
  intro p hp
  cases b
  · obtain ⟨y,hy,m⟩ := l.only hp
    rw [m.read_eq pos]
    exact (local_line a e (by norm_num) hy).trans (by norm_num)
  obtain ⟨y,hy,m⟩ := r.only hp
  have k : |t.rise (rate u ^ 4)| ≤ 1 := by
    apply (Lattice.rise_bound u t).trans
    have w := Lattice.tiny hu
    have f := pow_le_pow_left₀ w.1.le w.2 4
    rw [← pow_mul,show (2:ℕ)*2 = 4 by decide]
    linarith only [f]
  rw [m.read_eq pos]
  exact (dist_triangle _ _ _).trans
    ((add_le_add (local_line (Lock.Plate.axes_neg a) e k hy) (axial a k)).trans (by norm_num))

end VertexDecision.Universal.Distance
