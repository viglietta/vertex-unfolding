import VertexDecision.CornerPins
import Mathlib.Data.Fintype.BigOperators

namespace VertexDecision.Cap.Links
open Relation

variable {V E : Type} {P Q : V → Type} (G : Links V E) (H : ∀ v, Links (P v) (Q v))
  (l : ∀ e, P (G.left e)) (r : ∀ e, P (G.right e))

def replace : Links (Σ v, P v) (E ⊕ Σ v, Q v) where
  left
    | .inl e => ⟨G.left e,l e⟩
    | .inr ⟨v,b⟩ => ⟨v,(H v).left b⟩
  right
    | .inl e => ⟨G.right e,r e⟩
    | .inr ⟨v,b⟩ => ⟨v,(H v).right b⟩

theorem replace_connected (c : G.Connected) (hc : ∀ v, (H v).Connected) :
    (G.replace H l r).Connected := by
  let R := G.replace H l r
  have localPath (v : V) (a b : P v) : ReflTransGen R.Adj ⟨v,a⟩ ⟨v,b⟩ := by
    induction hc v a b with
    | refl => exact .refl
    | tail _ s ih =>
      rcases s with ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ih.tail (R.edge (.inr ⟨v,i⟩))
      · exact ih.tail ⟨.inr ⟨v,i⟩,.inr ⟨rfl,rfl⟩⟩
  rintro ⟨x,a⟩ ⟨y,b⟩
  induction c x y with
  | refl => exact localPath x a b
  | tail _ e ih =>
    rcases e with ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ((ih (l i)).tail (R.edge (.inl i))).trans (localPath _ (r i) b)
    · have s : R.Adj ⟨_,r i⟩ ⟨_,l i⟩ := ⟨.inl i,.inr ⟨rfl,rfl⟩⟩
      exact ((ih (r i)).tail s).trans (localPath _ (l i) b)

theorem replace_tree [Fintype V] [Fintype E] [∀ v, Fintype (P v)] [∀ v, Fintype (Q v)]
    (t : G.Tree) (a : V) (f : ∀ v, P v) (ht : ∀ v, (H v).Tree) :
    (G.replace H l r).Tree := by
  refine tree _ (G.replace_connected H l r t.1 (fun v => (ht v).1)) ?_
  have h : ∀ v, Fintype.card (P v) = Fintype.card (Q v)+1 :=
    fun v => ((H v).tree_card (f v) (ht v)).symm
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_sigma]
  simp [h,Finset.sum_add_distrib]
  have n := G.tree_card a t
  omega

def bridge : Links (V ⊕ E ⊕ E) (E ⊕ E ⊕ E) where
  left
    | .inl e => .inl (G.left e)
    | .inr h => .inr h
  right
    | .inl e => .inr (.inl e)
    | .inr (.inl e) => .inr (.inr e)
    | .inr (.inr e) => .inl (G.right e)

theorem bridge_connected (c : G.Connected) : G.bridge.Connected := by
  let B := G.bridge
  have across (e : E) : ReflTransGen B.Adj (.inl (G.left e)) (.inl (G.right e)) :=
    ((ReflTransGen.single (B.edge (.inl e))).tail (B.edge (.inr (.inl e)))).tail
      (B.edge (.inr (.inr e)))
  have path (u v : V) : ReflTransGen B.Adj (.inl u) (.inl v) := by
    induction c u v with
    | refl => exact .refl
    | tail _ s ih =>
      rcases s with ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ih.trans (across i)
      · exact ih.trans (B.reverse (across i))
  have near (x : V ⊕ E ⊕ E) : ∃ v, ReflTransGen B.Adj (.inl v) x := by
    rcases x with v|e|e
    · exact ⟨v,.refl⟩
    · exact ⟨_,.single (B.edge (.inl e))⟩
    · exact ⟨_,B.reverse (.single (B.edge (.inr (.inr e))))⟩
  intro x y
  obtain ⟨u,a⟩ := near x
  obtain ⟨v,b⟩ := near y
  exact ((B.reverse a).trans (path u v)).trans b

theorem bridge_tree [Fintype V] [Fintype E] (a : V) (t : G.Tree) : G.bridge.Tree := by
  refine tree _ (G.bridge_connected t.1) ?_
  simp only [Fintype.card_sum]
  have n := G.tree_card a t
  omega

theorem attach_tree {B : Type} [Fintype V] [Fintype E] [Fintype B]
    (a : V) (t : G.Tree) (f : B → V) : (G.attach f).Tree := by
  refine tree _ (G.attach_connected f t.1) ?_
  simp only [Fintype.card_sum]
  have n := G.tree_card a t
  omega

end VertexDecision.Cap.Links
