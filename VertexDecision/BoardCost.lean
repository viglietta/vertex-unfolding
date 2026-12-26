import VertexDecision.GridCapacity
import VertexDecision.SurfaceCost

noncomputable section
set_option synthInstance.maxSize 16384

namespace VertexDecision.Cap.Pins
open scoped Classical

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)

def Within (b : ℕ) : Prop :=
  ∀ {r : A.Tile} (sel : Nonroot r → Fin 3),
    Fintype.card (A.FinalFaces sel) + 330489 ≤ 543784*b ∧
    Fintype.card (A.FinalVertices sel) + 185670 ≤ 305505*b

theorem size_of_capacity {b : ℕ}
    (c : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    A.Within b := by
  intro r sel
  have := A.faces_exact sel
  have := A.vertices_exact sel
  omega

end VertexDecision.Cap.Pins

namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array Cap
open scoped Classical

variable {n m : ℕ} {s : ℝ}

theorem Skeleton.corners {M E : Type} [Fintype M] [Fintype E] [Nonempty M]
    (G : Skeleton M E) (h : Tiny s) :
    Fintype.card (G.kit h).Flag ≤ 18*Fintype.card M + 9*Fintype.card (Tags G.kind) := by
  rw [← (G.kit h).pins.plates.plate_flags,Flags.index]
  let cost : G.Panels → ℕ := Sum.elim (fun _ => 18) (fun _ => 9)
  have per (x : G.Panels) : Flags.mass ((G.kit h).pins.plates.uses x) ≤ cost x := by
    cases x with
    | inl u => exact G.bounded h _
    | inr t => exact (G.kit h).sides _
  apply (Finset.sum_le_sum (s := Finset.univ) (fun u _ => per u)).trans
  rw [Fintype.sum_sum_type]
  simp [cost,Nat.mul_comm]

theorem Skeleton.capacity {M E : Type} [Fintype M] [Fintype E] [Nonempty M]
    (G : Skeleton M E) (h : Tiny s)
    (tags : Fintype.card (Tags G.kind) ≤ 3*Fintype.card E) :
    Fintype.card G.Panels + 3 ≤ 4*Fintype.card M ∧
    Fintype.card (G.kit h).Flag + 27 ≤ 45*Fintype.card M := by
  have := G.corners h
  have := G.graph.tree_card (Classical.arbitrary M) G.tree
  unfold Panels
  rw [Fintype.card_sum]
  omega

theorem machine_count (Q : Fin m → Equation (Fin n)) (h : Tiny s) :
    Fintype.card (skeleton Q (Scale.fourth h.1 h.sm)).Panels + 3 ≤ 4*panelBudget (n+3*m) ∧
    Fintype.card (machine Q h).Flag + 27 ≤ 45*panelBudget (n+3*m) := by
  have c := (skeleton Q (Scale.fourth h.1 h.sm)).capacity h (tag_count Q (s^4))
  exact ⟨c.1.trans (Nat.mul_le_mul_left 4 (grid_count Q)),
    c.2.trans (Nat.mul_le_mul_left 45 (grid_count Q))⟩

def budget (a b l : ℕ) := panelBudget (416+295*(a+b*(6*l+12)+1))

theorem formula_count {V : Type} [Fintype V] [RealSystem.Enumeration V]
    {l : ℕ} (t : ETR.Formula V) (small : RealSystem.Circuit.bits l t) (h : Tiny s) :
    let Q := (Reduction.generate t).equations
    let p := budget (Fintype.card V) t.size l
    Fintype.card (skeleton Q (Scale.fourth h.1 h.sm)).Panels + 3 ≤ 4*p ∧
    Fintype.card (machine Q h).Flag + 27 ≤ 45*p := by
  have c := machine_count (Reduction.generate t).equations h
  have a : panelBudget (Reduction.generate t).side ≤ budget (Fintype.card V) t.size l :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Reduction.generate_size t small) 1) 2)
  exact ⟨c.1.trans (Nat.mul_le_mul_left 4 a),c.2.trans (Nat.mul_le_mul_left 45 a)⟩

theorem machine_size (Q : Fin m → Equation (Fin n)) (h : Tiny s) :
    (machine Q h).pins.Within (panelBudget (n+3*m)) :=
  (machine Q h).pins.size_of_capacity (machine_count Q h)

theorem formula_size {V : Type} [Fintype V] [RealSystem.Enumeration V]
    {l : ℕ} (t : ETR.Formula V) (small : RealSystem.Circuit.bits l t) (h : Tiny s) :
    (machine (Reduction.generate t).equations h).pins.Within (budget (Fintype.card V) t.size l) :=
  (machine _ h).pins.size_of_capacity (formula_count t small h)

end VertexDecision.Trace.Build
