import VertexDecision.GridClock
import VertexDecision.NumberedGates
import VertexDecision.PolynomialOutput

noncomputable section
namespace VertexDecision.Trace.Build
open VertexDecision.Array Scan Cap RealSystem
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 580000

def frontBudget (k b : ℕ) := b^2 + 1 + b^2 + gridBudget b +
  Skeleton.chartCost (45*b) (4*b) (4*b) k

variable {V : Type} [Fintype V] [Enumeration V] (t : ETR.Formula V)

def front (d : Constants) :=
  let Q := (Reduction.generate t).equations
  let W := (boards Q).chartRun fixed_tiny (westAnchor Q fixed_tiny) (order (armId Q))
    d.signs d.rotation d.spread
  (W.1,Reduction.work t + gridWork Q + W.2)

theorem side_le :
    panelBudget (Reduction.generate t).side ≤ area (inputLength t) := by
  have z : (Reduction.generate t).side ≤ 416+295*(12*inputLength t+1) :=
    (Circuit.linear_size t).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 295
      (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (Nat.le_succ _)) 1)) _)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right z 1) 2)

theorem source_le :
    Reduction.work t ≤ area (inputLength t)^2+1+area (inputLength t)^2 := by
  have h : 416+295*(12*Circuit.length t+1) ≤ area (inputLength t) := by
    unfold area inputLength panelBudget
    have e : 416+295*(12*Circuit.length t+1) ≤ 416+295*(12*(Circuit.length t+1)+1)+1 := by omega
    refine e.trans (le_trans ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2592004992)))
    exact Nat.le_self_pow (by decide) _
  have y : 12*Circuit.mass t ≤ area (inputLength t) := by
    unfold Circuit.length at h
    omega
  exact (Reduction.work_bound t).trans (Nat.add_le_add
    (Nat.add_le_add_right (Nat.pow_le_pow_left y 2) 1) (Nat.pow_le_pow_left h 2))

theorem front_ok (d : Constants) :
    let Q := (Reduction.generate t).equations
    let b := area (inputLength t)
    (front t d).1 = coordinates Q d ∧ (front t d).2 ≤ frontBudget d.signs.card b := by
  intro Q b
  have cap := count_by_length t
  have x : Fintype.card (boards Q).Panels ≤ 4*b := (Nat.le_add_right _ _).trans cap.1
  have y : Fintype.card (printKit Q).Flag ≤ 45*b := (Nat.le_add_right _ _).trans cap.2
  have e := (boardPins Q).graph.tree_card ((boardPins Q).owner (boardPins Q).root) (boardPins Q).tree
  have a : (order (armId Q)).length ≤ 4*b := by
    rw [order_size]
    exact (Nat.le_succ _).trans (e.le.trans x)
  have z := (boards Q).chartRun_ok fixed_tiny (westAnchor Q fixed_tiny) (order (armId Q))
    d.signs d.rotation d.spread
  exact ⟨z.1,Nat.add_le_add (Nat.add_le_add (source_le t) (gridWork_le Q (side_le t)))
    (z.2.trans (Skeleton.chartCost_mono y x a))⟩

end VertexDecision.Trace.Build
