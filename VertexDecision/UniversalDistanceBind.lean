import VertexDecision.UniversalDistanceLayout

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

variable {h : 0 < u} {I : Type} {B : Block I} {M : I → Motion} {l t : V2}

def Attached (u : ℤ) (B : Block I) (M : I → Motion) (l t : V2) :=
  (∀ i ∈ B.first, ∀ x, (scaledM (unit u) M i).go x = x+l) ∧
  (∀ i ∈ B.last, ∀ x, (scaledM (unit u) M i).go x = x+t)

def Registered (D : Design Q s) (h : 0 < u) (M : Lattice.Parts Q → Motion) :=
  ∀ p : Address Q, Attached u (blockAt u h p) (M ∘ Lattice.insertAt p)
    (D.pos p.val.port.slot.left) (D.pos p.val.port.slot.right)

theorem scaled_pin (h : 0 < u) {B : Universal.Board I} (e : B.rigid M)
    {i j : I} {v w : XY} (k : (⟨i,j,v,w⟩ : Pin I) ∈ B.pins) :
    (scaledM (unit u) M i).go (read u v) = (scaledM (unit u) M j).go (read u w) := by
  apply smul_right_injective _ (Lattice.unit_pos h).ne'
  dsimp only
  rw [scaledM,scaledM,at_scale h,at_scale h]
  exact e.1.1 _ k

theorem read_zero (h : 0 < u) : read u 0 = 0 := (Lattice.At.zero u).read_eq h

theorem drift {x l : V2} (b : Slide.Near (1/100) l) :
    dist (x+l) x ≤ 1/100 := by
  rw [← near_iff,add_sub_cancel_left]
  exact b

theorem midpoint_bound {f : Motion} {v y t : V2}
    (a : dist (f.go 0) (y-t) ≤ r) (b : dist (f.go v) (y+t) ≤ r) :
    dist (f.go ((1/2:ℝ) • v)) y ≤ r := by
  have eq : f.go ((1/2:ℝ) • v) = (1/2:ℝ) • (f.go 0+t) + (1/2:ℝ) • (f.go v-t) := by
    rw [Motion.go_zero,Motion.go_eq,Motion.go_eq,Motion.vec_smul]
    module
  have l : f.go 0+t ∈ Metric.closedBall y r := by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_assoc,← neg_sub,← sub_eq_add_neg]
    exact (dist_eq_norm _ _).symm.trans_le a
  have k : f.go v-t ∈ Metric.closedBall y r := by
    rw [Metric.mem_closedBall,dist_eq_norm,sub_sub,add_comm t y]
    exact (dist_eq_norm _ _).symm.trans_le b
  rw [eq]
  exact (convex_closedBall y r) l k (by norm_num) (by norm_num) (by norm_num)

theorem view_coord {z : ℤ} {B : Universal.Board I} (w : Bar.Install B z)
    (eq : unit u = Bar.units z) (M : I → Motion)
    (j : I) (q : XY) :
    (scaledM (unit u) M (w.node .stem)).go
      (read u (w.offset .stem) + w.view M j q) =
    (scaledM (unit u) M j).go (read u q) := by
  have pos : 0 < unit u := eq.symm ▸ w.positive
  have scale (m : Motion) (x : V2) :
      unit u • (reduce (unit u) m).go x = m.go (unit u • x) := by
    rw [reduce_go pos,zoom,smul_inv_smul₀ pos.ne']
  apply smul_right_injective _ pos.ne'
  dsimp only
  rw [scaledM,scaledM,scale,scale,smul_add,Lattice.read,Lattice.read,smul_inv_smul₀ pos.ne',
    smul_inv_smul₀ pos.ne',Motion.go_add,Bar.Install.view,Bar.Install.chart,← eq,
    smul_inv_smul₀ pos.ne']
  exact (w.frame M .stem).restore _

end VertexDecision.Universal.Distance
