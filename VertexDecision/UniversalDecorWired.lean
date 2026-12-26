import VertexDecision.UniversalDecorSelect

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Cap Relation
open Trace.Build
open VertexDecision.Array (Equation)
open scoped Classical

variable {F G : Type} {D : Board F} {m n : ℕ} {u : ℤ} {h : 0 < u}
    {Q : Fin n → Equation (Fin m)} {d : ℕ}

open Wire (Sheet route)

def chooseEnd (a : Sound D) (flip : Weld D → Bool) (w : Weld D) (b : Bool) :=
  (key a w,decide (flip w = b))

theorem incidence (a : Sound D) (flip : Weld D → Bool) (w : Weld D) (b : Bool) :
    Exclusive.incidence D.pins (chooseEnd a flip w b) = (main flip w b,anchor a w) := by
  simp only [Exclusive.incidence,chooseEnd,decide_eq_true_eq,at_weld a,main]
  split <;> rfl

theorem anchors (a : Sound D) (t : D.graph.Tree) (c : Exclusive.Clear D.pins)
    (flip : Weld D → Bool) :
    Function.Injective (fun p : Weld D × Bool => (main flip p.1 p.2,anchor a p.1)) := by
  rintro ⟨w,b⟩ ⟨v,j⟩ e
  change (main flip w b,anchor a w) = (main flip v j,anchor a v) at e
  rw [← incidence,← incidence] at e
  have eq := c.injective e
  obtain rfl := key_injective a t (congrArg Prod.fst eq)
  have k : decide (flip w = b) = decide (flip w = j) := congrArg Prod.snd eq
  cases g : flip w <;> cases b <;> cases j <;> simp_all only [Bool.false_eq_true,
    Bool.true_eq_false,decide_true,decide_false]

def orient (h : 0 < u) (Q : Fin n → Equation (Fin m))
    (w : Weld (route u h Q).board) : Bool :=
  active ((route u h Q).board.welds.get w).2

theorem roles (h : 0 < u) (Q : Fin n → Equation (Fin m)) (w : Weld (route u h Q).board) :
    active (main (orient h Q) w false) = true ∧ active (main (orient h Q) w true) = false := by
  have n := opposite _ (List.get_mem _ w)
  unfold main orient
  cases a : active ((route u h Q).board.welds.get w).1 <;>
    cases b : active ((route u h Q).board.welds.get w).2 <;>
    simp only [a,b,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false] at n ⊢
  all_goals simp_all

theorem chosen (h : 0 < u) (Q : Fin n → Equation (Fin m)) (w : Weld (route u h Q).board)
    (b : Bool) : anchor (aligned h Q) w ∈ Wire.points u h Q (main (orient h Q) w b) := by
  have q := Wire.pins _ (List.get_mem _ (key (aligned h Q) w))
  rw [at_weld] at q
  unfold main
  split
  · exact q.1
  exact q.2

theorem physical (h : 0 < u) (big : 10^9 ≤ u) (Q : Fin n → Equation (Fin m)) (d : ℕ) :
    let D := (route u h Q).board
    D.welds.Nodup ∧
    (∀ w, ∃! i : Key D, pair (D.pins.get i) = D.welds.get w ∧
      (D.pins.get i).left = (D.pins.get i).right) ∧
    (∀ w z : Weld D, D.welds.get w ≠ (D.welds.get z).swap) ∧
    Function.Injective (fun p : Weld D × Bool =>
      (main (orient h Q) p.1 p.2,anchor (aligned h Q) p.1)) ∧
    (graph d (orient h Q)).Tree ∧
    Fintype.card (Face D d) = Fintype.card (Sheet u h Q) + D.welds.length * (2*d+6) ∧
    Fintype.card (Face D d) ≤ Wire.maximum (m+3*n) * (2*d+7) := by
  have a := aligned h Q
  have t := Wire.tree h big Q
  refine ⟨welds_nodup a t,assigned a t,no_reverse a t,
    anchors a t (Exclusive.clear h Q) _,reference h big Q d _,count_faces _ _,?_⟩
  exact (count_bound ((route u h Q).root (.main 0 0)) a t d).trans
    (Nat.mul_le_mul_right _ (Wire.count_all u h Q))

def wiredKit (h : 0 < u) (big : 10^9 ≤ u) (Q : Fin n → Equation (Fin m))
    (r : Rims (orient h Q)) {L : ℚ} (large : 40000 ≤ L) (d : ℕ)
    (scale : Face (route u h Q).board d → ℝ) :
    Kit (Face (route u h Q).board d) (Edge (route u h Q).board d) :=
  kit ((route u h Q).root (.main 0 0)) (aligned h Q) (Wire.tree h big Q)
    (r.base (Exclusive.clear h Q)) large d scale

end VertexDecision.Universal.Decor
