import VertexDecision.UniversalDecorKeys
import VertexDecision.UniversalRunTree

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Cap Relation
open Trace.Build
open VertexDecision.Array (Equation)
open scoped Classical

variable {F G : Type} {D : Board F} {m n : ℕ} {u : ℤ} {h : 0 < u}
    {Q : Fin n → Equation (Fin m)} {d : ℕ}

abbrev Branch (D : Board F) (d : ℕ) := Weld D × Stock.Arm d
abbrev Face (D : Board F) (d : ℕ) := F ⊕ Branch D d
abbrev Edge (D : Board F) (d : ℕ) := Key D ⊕ Branch D d

variable {flip : Weld D → Bool} {w : Weld D}

def main (flip : Weld D → Bool) (w : Weld D) (b : Bool) : F :=
  if flip w = b then (D.welds.get w).1 else (D.welds.get w).2

def copy (flip : Weld D → Bool) (w : Weld D) : Stock.Piece d → Face D d :=
  Sum.elim (Sum.inl ∘ main flip w) (fun a => .inr (w,a))

def tie (a : Sound D) (w : Weld D) : Stock.Tie d → Edge D d
  | none => .inl (key a w)
  | some x => .inr (w,x)

def graph (d : ℕ) (flip : Weld D → Bool) : Links (Face D d) (Edge D d) where
  left := Sum.elim (Sum.inl ∘ D.graph.left) Sum.inr
  right := Sum.elim (Sum.inl ∘ D.graph.right)
    (fun p => copy flip p.1 ((Stock.graph d).right (some p.2)))

theorem main_ne (a : Sound D) (t : D.graph.Tree) (flip : Weld D → Bool) (w : Weld D) :
    main flip w false ≠ main flip w true := by
  have k := weld_ne a t w
  cases g : flip w <;> simp [main,g]
  · exact k
  exact k.symm

theorem copy_inj (a : Sound D) (t : D.graph.Tree) (flip : Weld D → Bool) (w : Weld D) :
    Function.Injective (copy (d:=d) flip w) := by
  have k := main_ne a t flip w
  rintro (b|i) (c|j) e <;> simp only [copy,Sum.elim_inl,Sum.elim_inr,Function.comp_apply] at e
  · cases b <;> cases c <;> simp [k,k.symm] at e ⊢
  · contradiction
  · contradiction
  exact congrArg _ (congrArg Prod.snd (Sum.inr.inj e))

theorem tie_inj (a : Sound D) (t : D.graph.Tree) {w z : Weld D} {i j : Stock.Tie d}
    (e : tie a w i = tie a z j) : w = z ∧ i = j := by
  cases i <;> cases j <;> simp [tie] at e ⊢ <;> first | exact key_injective a t e | exact e

theorem old_left (d : ℕ) (flip : Weld D → Bool) (i : Key D) :
    (graph d flip).left (.inl i) = .inl (D.graph.left i) := rfl

theorem old_right (d : ℕ) (flip : Weld D → Bool) (i : Key D) :
    (graph d flip).right (.inl i) = .inl (D.graph.right i) := rfl

theorem main_edge (a : Sound D) (d : ℕ) (flip : Weld D → Bool) (w : Weld D) :
    (graph d flip).left (.inl (key a w)) = .inl (D.welds.get w).1 ∧
    (graph d flip).right (.inl (key a w)) = .inl (D.welds.get w).2 := by
  rw [old_left,old_right,Board.graph]
  simp only [at_weld a,and_self]

theorem oriented (a : Sound D) (flip : Weld D → Bool) (w : Weld D) (i : Stock.Tie d) :
    let e := tie a w i
    let l := copy flip w ((Stock.graph d).left i)
    let r := copy flip w ((Stock.graph d).right i)
    ((graph d flip).left e = l ∧ (graph d flip).right e = r) ∨
    ((graph d flip).left e = r ∧ (graph d flip).right e = l) := by
  cases i with
  | some => exact .inl ⟨rfl,rfl⟩
  | none =>
    have k := main_edge a d flip w
    change ((graph d flip).left (.inl (key a w)) = .inl (main flip w false) ∧
      (graph d flip).right (.inl (key a w)) = .inl (main flip w true)) ∨
      ((graph d flip).left (.inl (key a w)) = .inl (main flip w true) ∧
      (graph d flip).right (.inl (key a w)) = .inl (main flip w false))
    cases g : flip w <;> simp [main,g,k.1,k.2]

theorem copy_edge (a : Sound D) (flip : Weld D → Bool) (w : Weld D)
    {i j : Stock.Piece d} (e : (Stock.graph d).Adj i j) :
    (graph d flip).Adj (copy flip w i) (copy flip w j) := by
  rcases e with ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨_,oriented a flip w k⟩
  exact ⟨_,Or.symm (oriented a flip w k)⟩

end VertexDecision.Universal.Decor
