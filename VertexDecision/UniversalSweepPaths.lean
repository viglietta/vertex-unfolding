import VertexDecision.UniversalSweepTravel

noncomputable section
namespace VertexDecision.Universal.Travel
open Flare Tilt Cap Relation Decor
open Lock.Plate (Perimeter)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false
variable {F : Type} {D : Board F} {flip : Weld D → Bool}
    {c : Base flip} {L : ℚ} {d : ℕ}

def tiePoint (c : Base flip) : Decor.Key D ⊕ Decor.Key D → V2
  | .inl k => c.point (.inl (k,true))
  | .inr k => c.point (.inl (k,false))

structure Drawing (c : Base flip) (L : ℚ) where
  f : F → V2 → P2
  w : F → ℝ
  b : F → V2 → ℝ
  fit : ∀ u, PatternFit (c.rim u) 1 (w u) (b u) (f u)
  own : ∀ u, ∀ x ∈ Lock.Plate.corners (c.rim u), b u x ≤ w u
  left : ∀ k, b (D.graph.left k) (tiePoint c (.inl k)) ≤ w (D.graph.right k)
  right : ∀ k, b (D.graph.right k) (tiePoint c (.inr k)) ≤ w (D.graph.left k)
  socket : ∀ z j, b (main flip z false) (c.point (.inr (z,j))) ≤ Stock.RowAxis.width L
  back : ∀ z, Stock.RowAxis.width L ≤ w (main flip z false)

namespace Drawing
variable (s : Drawing c L)

def image (d : ℕ) : Face D d → V2 → P2 :=
  Sum.elim s.f fun q => Lens.applyTo (Fabric.factor L • Stock.RowAxis.axis L d q.2.1 q.2.2)

def width (d : ℕ) : Face D d → ℝ :=
  Sum.elim s.w fun _ => Stock.RowAxis.width L

def limit (d : ℕ) : Face D d → V2 → ℝ :=
  Sum.elim s.b fun _ _ => Stock.RowAxis.width L

def Walk (d : ℕ) :=
  Entry (Decor.graph d flip) (outline c L d) (joint L c.point) (s.image d)

theorem extend {x y : F} (a : Entry D.graph c.rim (tiePoint c) s.f x y) :
    s.Walk d (.inl x) (.inl y) := by
  rcases a with ⟨k,⟨rfl,rfl,g⟩|⟨rfl,rfl,g⟩⟩
  · exact ⟨.inl k,.inl ⟨rfl,rfl,g⟩⟩
  exact ⟨.inl k,.inr ⟨rfl,rfl,g⟩⟩

theorem toward (big : 40000 ≤ L) (p : Branch D d) :
    s.Walk d ((Decor.graph d flip).right (.inr p)) (.inr p) :=
  ⟨.inr p,.inr ⟨rfl,rfl,(Stock.RowAxis.row big p.2.1 p.2.2).2⟩⟩

theorem along (big : 40000 ≤ L) (z : Weld D) (j : Bool) (i : Fin (d+3)) :
    ReflTransGen (s.Walk d) (.inl (main flip z false)) (.inr (z,j,i)) := by
  have build (n : ℕ) (h : n ≤ d+3) :
      ReflTransGen (s.Walk d) (.inl (main flip z false)) (copy flip z (Stock.node d j n)) := by
    induction h using Nat.decreasingInduction with
    | self => simp [Stock.node,copy]; exact .refl
    | of_succ n h ih =>
      rw [Stock.node,dite_eq_left (show n < d+3 from h)]
      exact ih.tail (s.toward big (z,j,⟨n,h⟩))
  have a := build i.val i.isLt.le
  rw [Stock.node,dite_eq_left i.isLt] at a
  exact a

def Reached (root : F) := ∀ i, ReflTransGen (Entry D.graph c.rim (tiePoint c) s.f) root i

theorem all (big : 40000 ≤ L) {root : F} (reach : s.Reached root) (v : Face D d) :
    ReflTransGen (s.Walk d) (.inl root) v := by
  have base (i : F) : ReflTransGen (s.Walk d) (.inl root) (.inl i) := by
    induction reach i with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (s.extend e)
  rcases v with i|⟨z,j,i⟩
  · exact base i
  exact (base _).trans (s.along big z j i)

end Drawing
end VertexDecision.Universal.Travel
