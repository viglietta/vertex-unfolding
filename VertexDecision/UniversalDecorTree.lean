import VertexDecision.UniversalDecorGraph

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Cap Relation
open Trace.Build
open VertexDecision.Array (Equation)
open scoped Classical

variable {F G : Type} {D : Board F} {m n : ℕ} {u : ℤ} {h : 0 < u}
    {Q : Fin n → Equation (Fin m)} {d : ℕ}

theorem count_branch (D : Board F) (d : ℕ) :
    Fintype.card (Branch D d) = D.welds.length * (2*d+6) := by
  simp [Branch,Stock.Arm,Weld,Fintype.card_prod,Nat.mul_add]

theorem count_faces [Fintype F] (D : Board F) (d : ℕ) :
    Fintype.card (Face D d) = Fintype.card F + D.welds.length * (2*d+6) := by
  rw [show Fintype.card (Face D d) = _ from Fintype.card_sum,count_branch]

theorem count_edges (D : Board F) (d : ℕ) :
    Fintype.card (Edge D d) = D.pins.length + D.welds.length * (2*d+6) := by
  rw [show Fintype.card (Edge D d) = _ from Fintype.card_sum,count_branch,Fintype.card_fin]

theorem lift_main (t : D.graph.Tree) (d : ℕ) (flip : Weld D → Bool) (x y : F) :
    ReflTransGen (graph d flip).Adj (.inl x) (.inl y) := by
  induction t.1 x y with
  | refl => exact .refl
  | tail _ step ih =>
    rcases step with ⟨i,e⟩
    exact ih.tail ⟨.inl i,e.imp
      (fun k => ⟨congrArg Sum.inl k.1,congrArg Sum.inl k.2⟩)
      (fun k => ⟨congrArg Sum.inl k.1,congrArg Sum.inl k.2⟩)⟩

theorem lift_joint (a : Sound D) (flip : Weld D → Bool) (w : Weld D) (i j : Stock.Piece d) :
    ReflTransGen (graph d flip).Adj (copy flip w i) (copy flip w j) := by
  induction (Stock.tree d).1 i j with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (copy_edge a flip w e)

theorem connected (a : Sound D) (t : D.graph.Tree) (d : ℕ) (flip : Weld D → Bool) :
    (graph d flip).Connected := by
  have enter (x : Face D d) : ∃ i : F, ReflTransGen (graph d flip).Adj x (.inl i) := by
    rcases x with i|⟨w,p⟩
    · exact ⟨i,.refl⟩
    exact ⟨main flip w false,lift_joint a flip w (.inr p : Stock.Piece d) (.inl false)⟩
  intro x y
  obtain ⟨i,p⟩ := enter x
  obtain ⟨j,q⟩ := enter y
  exact p.trans ((lift_main t d flip i j).trans ((graph d flip).reverse q))

theorem tree [Fintype F] (root : F) (a : Sound D) (t : D.graph.Tree) (d : ℕ)
    (flip : Weld D → Bool) : (graph d flip).Tree := by
  apply Links.tree _ (connected a t d flip)
  have e := D.graph.tree_card root t
  rw [Fintype.card_fin] at e
  rw [count_edges,count_faces,add_right_comm,e]

theorem count_bound [Fintype F] (root : F) (a : Sound D) (t : D.graph.Tree) (d : ℕ) :
    Fintype.card (Face D d) ≤ Fintype.card F * (2*d+7) := by
  have e := D.graph.tree_card root t
  rw [Fintype.card_fin] at e
  have l := a.order.length_le
  rw [List.length_map] at l
  rw [count_faces,show 2*d+7 = (2*d+6)+1 by omega,Nat.mul_succ (Fintype.card F) (2*d+6),add_comm]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right (2*d+6)
    (show D.welds.length ≤ Fintype.card F by omega)) _

theorem reference (h : 0 < u) (big : 10^9 ≤ u) (Q : Fin n → Equation (Fin m))
    (d : ℕ) (flip : Weld (Wire.route u h Q).board → Bool) :
    (graph d flip).Tree :=
  tree (.inl (Wire.center u h Q (.main 0 0))) (aligned h Q) (Wire.tree h big Q) d flip

end VertexDecision.Universal.Decor
