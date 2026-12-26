import VertexDecision.UniversalCircuit
import VertexDecision.General

noncomputable section
namespace VertexDecision.Universal
open Flare Trace.Build Slide
open VertexDecision.Array (Parallel Scale shifts shift Equation schedule Tie)

variable {F : Type} {D : Board F} {M : F → Motion} {d s : ℝ}
    {a b : F} {n m : ℕ} {Q : Fin m → Equation (Fin n)}

theorem Gauge.shifts {u v : V2} (k : Gauge D d a b u v) (h : Study D d M)
    (f : Parallel (M a).go) (g : Parallel (M b).go) :
    Tie u v (shift (M a).go) (shift (M b).go) := by
  rw [shift,shift,Motion.go_zero,Motion.go_zero]
  exact k.read h f g

theorem Circuit.array (C : Circuit D d s Q) (w : D.rigid M)
    (h : Study D d (scaledM d M)) (base : ∀ x, (scaledM d M (C.A 0 0)).go x = x) :
    VertexDecision.Array.Board Q (rows (scaledM d M) C.A) (rows (scaledM d M) C.B) s (s^4) := by
  let P := scaledM d M
  have main := C.spine h base
  have pa (i j : ℕ) (hi : i ≤ n+3*m) (hj : j ≤ n+3*m) :
      Parallel (P (C.A i j)).go := (main.body i j hi hj).1
  have pb (i j : ℕ) (hi : i < n+3*m) (hj : j < n+3*m) :
      Parallel (P (C.B i j)).go := by
    have p := pa (i+1) j hi hj.le
    exact (VertexDecision.Array.vertical p ((C.aux i hi j hj).read h p C.pos C.sm)).1
  have st (i : ℕ) (hi : i < n+3*m) {l r : ℝ} (k : Stops D d (C.A i 0) (C.A (i+1) 0) l r)
      (x : |l| ≤ 1/1000) (y : |r| ≤ 1/1000) :=
    k.read h (pa i 0 hi.le (Nat.zero_le _)) (main.2.2 i hi 0 (Nat.zero_le _)) C.sm C.pos x y
  have small := (Scale.fourth C.pos C.sm).tiny
  have pos := (Scale.fourth C.pos C.sm).positive
  refine ⟨main,?_,?_,?_⟩
  · intro i hi j hj
    have p := pb i j hi hj
    exact ⟨(C.aux i hi j hj).read h (pa _ _ hi hj.le) C.pos C.sm,
      (C.column i hi j hj).shifts h p (pa _ _ hi hj),
      (C.slope i hi j hj).shifts h (pa _ _ hi.le hj.le) p⟩
  · intro i
    have hi := i.isLt
    have b : i.val < n+3*m := by omega
    have x := st i.val b (C.stops _ hi) (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith)
    exact ⟨x.1,x.2,(C.init _ hi).shifts h (pa _ _ b.le b.le) (pa _ _ b b)⟩
  intro t ht
  have g := C.tasks t ht
  have l := VertexDecision.Array.legal Q ht
  cases t with
  | unit i =>
    have k : |s^4| ≤ 1/1000 := by rw [abs_le]; constructor <;> linarith
    exact st i l.2 g k k
  | diagonal i j =>
    change Gauge .. at g
    exact g.shifts h (pa i j l.1.le l.2.le) (pa _ _ l.1 l.2)
  | sum i j =>
    change Gauge .. at g
    exact g.shifts h (pb i j (Nat.lt_of_succ_lt l.1) l.2) (pa _ _ l.1 l.2)
  | bar i j b =>
    change Rod .. at g
    simpa only [VertexDecision.Array.Task.activate,VertexDecision.Array.rod,
      VertexDecision.Array.delta,shifts,shift,rows,Motion.go_zero] using
        g.read w (pa i j l.1.le l.2.le) (pa _ _ l.1 l.2)

theorem Circuit.solve (C : Circuit D d s Q) (w : D.rigid M) :
    VertexDecision.Array.Satisfiable Q := by
  obtain ⟨_,r,h,b⟩ := w.study C.scale (C.A 0 0)
  exact (C.array r h b).sound (Scale.fourth C.pos C.sm)

theorem Circuit.source {V : Type} [Fintype V] [RealSystem.Enumeration V] {t : ETR.Formula V}
    (C : Circuit D d s (Reduction.generate t).equations) (w : D.rigid M) : ∃ x, t.eval x :=
  (Reduction.equations_iff t).mpr (C.solve w)

end VertexDecision.Universal
