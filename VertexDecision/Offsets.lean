import VertexDecision.Cap
import Flare.Plane

noncomputable section
namespace VertexDecision.Cap.Links
open Relation
open scoped Classical

variable {V E A : Type} [Fintype E] [AddCommGroup A] (G : Links V E)

def side (e : E) (v : V) : Prop :=
  ReflTransGen (G.erase e).Adj (G.left e) v

def displacement (jump : E → A) (v : V) : A :=
  ∑ e, if G.side e v then 0 else jump e

theorem across (tree : G.Tree) (jump : E → A) (k : E) :
    G.displacement jump (G.right k) - G.displacement jump (G.left k) = jump k := by
  rw [displacement,displacement,← Finset.sum_sub_distrib,Finset.sum_eq_single k]
  · have r : ¬G.side k (G.right k) := tree.2 k
    have l : G.side k (G.left k) := .refl
    rw [ite_eq_right r, ite_eq_left l, sub_zero]
  · intro e _ ne
    have same : G.side e (G.left k) ↔ G.side e (G.right k) :=
      (G.components tree e _ _).mp (.single ⟨⟨k,Ne.symm ne⟩,.inl ⟨rfl,rfl⟩⟩)
    simp only [same,sub_self]
  · simp

theorem unique_shift (tree : G.Tree) (jump : E → A) (x : V → A)
    (moves : ∀ e, x (G.right e) - x (G.left e) = jump e) (u v : V) :
    x u - G.displacement jump u = x v - G.displacement jump v := by
  have step (e : E) : x (G.left e) - G.displacement jump (G.left e) =
      x (G.right e) - G.displacement jump (G.right e) := by
    have h := (moves e).trans (G.across tree jump e).symm
    rw [sub_eq_sub_iff_sub_eq_sub] at h
    exact h.symm
  induction tree.1 u v with
  | refl => rfl
  | tail _ adj ih =>
    refine ih.trans ?_
    rcases adj with ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact step e
    · exact (step e).symm

variable {P : Type} (leftPin rightPin : E → P) (chart : V → P → A)

def place (v : V) (p : P) :=
  chart v p + G.displacement
    (fun e => chart (G.left e) (leftPin e) - chart (G.right e) (rightPin e)) v

theorem joints (tree : G.Tree) (e : E) :
    G.place leftPin rightPin chart (G.left e) (leftPin e) =
    G.place leftPin rightPin chart (G.right e) (rightPin e) := by
  unfold place
  have h := G.across tree
    (fun i => chart (G.left i) (leftPin i) - chart (G.right i) (rightPin i)) e
  exact (sub_eq_sub_iff_add_eq_add.mp h.symm).trans (add_comm _ _)

theorem differences (v : V) (p q : P) :
    G.place leftPin rightPin chart v p - G.place leftPin rightPin chart v q =
    chart v p - chart v q := by
  exact add_sub_add_right_eq_sub _ _ _

end VertexDecision.Cap.Links
