import VertexDecision.CopyPair
import VertexDecision.MarkTriangle

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Plane Separation DiskSection Branches
open scoped Classical

namespace Frame

def Interval (l : Form) (x : V3) := 0 ≤ l.atPt x ∧ l.atPt x ≤ 1

theorem Interval.mix_mem {l : Form} {a b : V3} (p : Interval l a) (q : Interval l b) (d : Depth) :
    Interval l (mix a b d.val) := by
  unfold Interval
  rw [mix_eval]
  constructor
  · exact add_nonneg (mul_nonneg d.rest.le p.1) (mul_nonneg d.lo.le q.1)
  linarith only [mul_le_mul_of_nonneg_left p.2 d.rest.le,mul_le_mul_of_nonneg_left q.2 d.lo.le]

variable (f : Frame) (t : Cuts) (r : Rates) (d : ℝ)

theorem interval_raw (i : Knot) : Interval f.beta (f.raw t i) := by
  have a : Interval f.beta f.A := by simp [Interval]
  have b : Interval f.beta f.B := by simp [Interval]
  have c : Interval f.beta f.C := by simp [Interval]
  have z : Interval f.beta f.D := by simp [Interval]
  have u := z.mix_mem a t.u
  have v := z.mix_mem b t.v
  have w := z.mix_mem c t.w
  rcases i with i|m
  · rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact a
    · exact b
    exact c
  rcases (by decide : ∀ m : Row, m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4) m with rfl|rfl|rfl|rfl|rfl
  · exact w.mix_mem u t.x
  · exact u
  · exact w.mix_mem c t.z
  · exact v
  exact w.mix_mem v t.y

theorem interval_tip (s : Short r d) (i : Socket) : Interval f.beta (f.tip t r d i) := by
  rcases i with i|⟨m,j⟩
  · exact f.interval_raw t (.inl i)
  exact (f.interval_raw t (.inr m)).mix_mem (f.interval_raw t (ray m j))
    ⟨_,(s m j).1,(s m j).2⟩

theorem exact_row (s : Short r d) (a : Certified (f.tip t r d)) {ε : ℝ} (p : 0 ≤ ε) :
    CopyAt ε (cells (f.tip t r d) 2) (f.tip t r d (port 2 false false))
      (f.tip t r d (port 2 true false)) := by
  have x := point_mem (f.tip t r d) (port_mem 2 true false)
  have y := point_mem (f.tip t r d) (port_mem 2 false false)
  have e : f.beta.atPt (f.tip t r d (port 2 true false)) = 0 := by
    simp [port,tip,ray,raw,Z,W,mix_eval]
  have b : f.beta.atPt (f.tip t r d (port 2 false false)) = 1 := f.betaB
  apply CopyAt.swap
  refine exact_copy (cells_finite _ _) (a.flat 2) x y f.beta (by rw [e,b];norm_num) ?_ p
  rintro _ ⟨i,_,rfl⟩
  rw [e,b]
  exact f.interval_tip t r d s i

end Frame

end VertexDecision.Cap.Patch
