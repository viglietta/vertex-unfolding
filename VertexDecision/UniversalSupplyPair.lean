import VertexDecision.UniversalSupplyGap

noncomputable section
namespace VertexDecision.Universal.Supply
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (rate unit Exact)
open Ten.Contact (transverseAxis compareCore rear)
open VertexDecision.Universal.Distance (shiftMotion shift_motion)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ}
  {z : Slot} {i : Fin 8} {t : Build.Test} {x y p r w : V2} {j k : ℝ}

theorem normal (a : Slide.Axes x y) (j : ℝ) :
    dot2 (y-j • x) y = 1 ∧ dot2 (y-j • x) (x+j • y) = 0 := by
  obtain ⟨l,r,f⟩ := a
  simp [dot2,sq2] at *
  constructor
  · linear_combination r - j*f
  linear_combination f + j*r - j*l - j^2*f

theorem behind (v : dot2 w y = 1) (h : dot2 w (x+j • y) = 0) (sm : |k| ≤ 1)
    {a : V2} (pt : a ∈ compareCore j k p x y) (r : V2) :
    dot2 w (a+r) ≤ dot2 w (p+r) := by
  simp only [compareCore,List.mem_cons,List.not_mem_nil,or_false] at pt
  have b : 0 ≤ 23/8+k := by linarith [(abs_le.mp sm).1]
  rcases pt with rfl|rfl|rfl|rfl <;> simp [dot2,rear] at *
  · linear_combination b - (23/8+k)*v
  · linear_combination -(1/10)*h
  · linear_combination (1/10)*h
  linarith only [v]

theorem moved {a : XY} (h : Lattice.At u a x) (r : V2) :
    (shiftMotion u r).go (realPt a) = unit u • (x+r) := by
  rw [h.real]
  ext <;> simp [Motion.go,shiftMotion,Lock.Plate.world,Lock.place,Lock.E,Lock.N] <;> ring

theorem half (hu : 0 < u) {qs : List XY} (a : Slide.Axes x y) (sm : |k| ≤ 1)
    (c : Exact u qs (compareCore j k p x y)) (r : V2) :
    ∀ z ∈ placed (shiftMotion u r) qs, dot2 (y-j • x) z ≤ unit u * dot2 (y-j • x) (p+r) := by
  rintro _ ⟨w,m,rfl⟩
  obtain ⟨b,d,h⟩ := c.only m
  rw [moved h]
  have t := normal a j
  have g := mul_le_mul_of_nonneg_left (behind t.1 t.2 sm d r) (Lattice.unit_pos hu).le
  simp [dot2] at g ⊢
  linarith only [g]

theorem separate (hu : 0 < u) {qs bs : List XY} (a : Slide.Axes x y) (sm : |k| ≤ 1)
    (l : Exact u qs (compareCore j 0 p x y))
    (h : Exact u bs (compareCore j k (p-k • y) (-x) (-y))) {v : V2}
    (g : dot2 (y-j • x) (p+r) ≤ dot2 (y-j • x) (p-k • y+v)) :
    Disjoint (interior (convexHull ℝ (placed (shiftMotion u r) qs)))
      (interior (convexHull ℝ (placed (shiftMotion u v) bs))) := by
  rw [separation_iff]
  refine .inr (.inr ⟨y-j • x,_,?_,half hu a (by norm_num) l r,?_⟩)
  · intro e
    have t := (normal a j).1
    rw [e] at t
    simp [dot2] at t
  intro z m
  apply (mul_le_mul_of_nonneg_left g (Lattice.unit_pos hu).le).trans
  have t := half hu (Lock.Plate.axes_neg a) sm h v z m
  rw [show -y-j • (-x) = -(y-j • x) by rw [smul_neg]; abel] at t
  simp [dot2] at t ⊢
  linarith only [t]

end VertexDecision.Universal.Supply
