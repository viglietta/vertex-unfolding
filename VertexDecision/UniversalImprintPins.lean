import VertexDecision.UniversalImprintLayout

noncomputable section
namespace VertexDecision.Universal.Imprint
open Flare Tilt Branches Ten Ten.World UniversalWrite
open Decor (Seating Rims Weld Sound main)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {F : Type} {D : Board F} {flip : Weld D → Bool} {d : ℕ}
    {r : Rims flip} {a : Sound D} {L : ℚ} {α : ℕ → Turn}

variable {g : F → V2 → V2}

def Pinned (r : Rims flip) (g : F → V2 → V2) :=
  ∀ p ∈ D.pins, g p.src (r.old p.src p.left) = g p.dst (r.old p.dst p.right)

theorem branch (s : Seating r a L) (α : ℕ → Turn) (g : F → V2 → V2)
    (w : Weld D) (j : Bool) (i : Fin (d+3)) :
    layout s d α g (.inr (w,j,i)) (real2 (Stock.outgoing L d (some (j,i)))) =
    layout s d α g (Decor.copy flip w (Stock.node d j (i.val+1)))
      (if i = Decor.last d then r.side w j else real2 (Stock.incoming L d (some (j,i)))) := by
  change g _ (localMap _ _ (Opening.layout _ _ _ _ _ _ (real2 (Stock.attachment _ _ _ _)))) = _
  rw [Stock.pinned,Opening.layout_pin false (by omega)]
  by_cases il : i = Decor.last d
  · have e : i.val+1 = d+3 := by rw [il]; rfl
    rw [e,Stock.node,dite_eq_right (by omega),ite_eq_left il,Stock.Built.socket]
    change _ = g _ (r.side w j)
    rw [s.side]
    rfl
  have ne : i.val ≠ d+2 := fun u => il (Fin.ext u)
  have p : i.val + 1 < d+3 := by omega
  rw [Stock.node,dite_eq_left p,ite_eq_right il,Stock.incoming,ite_eq_right (by omega)]
  simp [Decor.copy,layout,real2,show ((0,0):V2) = 0 by rfl]

theorem pinned [Fintype F] (s : Seating r a L) (α : ℕ → Turn) (h : Pinned r g)
    (root : F) (t : D.graph.Tree) (c : Exclusive.Clear D.pins) (big : 40000 ≤ L)
    (e : Decor.Edge D d) :
    let A := s.full root t c big d
    layout s d α g (A.graph.left e) (A.joint (.inl e)) =
    layout s d α g (A.graph.right e) (A.joint (.inr e)) := by
  rcases e with i|⟨w,j,i⟩
  · exact h _ (List.get_mem _ i)
  exact branch s α g w j i

end VertexDecision.Universal.Imprint
