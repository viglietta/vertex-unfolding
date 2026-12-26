import VertexDecision.OrientedSphereFlow
import VertexDecision.OrientedSpherePlane

noncomputable section
namespace VertexDecision.Direction
open Flare Relation
open scoped Classical

variable {V F : Type} {u : F → V → Prop} {a : V → V → Prop}

private def signOf (b : Prop) : ℝ := if b then 1 else -1

private theorem switch {b c : Prop} (e : b ↔ ¬ c) : signOf b = -signOf c := by
  by_cases w : c <;> simp [signOf,e,w]

variable [Fintype V] [Fintype F] {s : F → V3 → Prop} {p : V → V3}
    (h : PolyhedralSphere s p u a)

include h

theorem exists_of_sphere : Nonempty (Direction u a) := by
  choose t iso using chart h
  let z (f : F) := t f ∘ p
  let b (f : F) (i j : V) :=
    if a i j ∧ u f i ∧ u f j then signOf (Left (u f) (z f) i j) else 0
  refine Flux.direction h ⟨b,?_,?_,?_,?_⟩
  · intro f i j e
    simp [b,e]
  · intro f i j ij fi fj
    simp only [b,ite_eq_left (show a i j ∧ u f i ∧ u f j from ⟨ij,fi,fj⟩),signOf]
    split <;> norm_num
  · intro f i j ij
    by_cases m : u f i ∧ u f j
    · simp only [b,ij,h.both i j ij,m.1,m.2,and_self,ite_true]
      exact switch (left_reverse h (iso f).dist ij m.1 m.2)
    have n : ¬(u f j ∧ u f i) := fun e => m e.symm
    simp [b,ij,h.both i j ij,m,n]
  intro f i j k n ij ik fi fj fk
  simp only [b,ij,ik,fi,fj,fk,and_self,ite_true]
  exact switch (left_through h (iso f).dist n ij ik fi fj fk)

theorem prescribe {f : F} {i j : V} (requested : Prop) :
    ∃ D : Direction u a, (D.forward f i j ↔ requested) := by
  obtain ⟨D⟩ := exists_of_sphere h
  by_cases q : D.forward f i j ↔ requested
  · exact ⟨D,q⟩
  exact ⟨D.flip,show ¬ D.forward f i j ↔ requested from by tauto⟩

theorem coherent_of_agrees (D : Direction u a) {d : F → V3 → V2}
    (rigid : ∀ f, Rigid (s f) (d f)) (ok : ∀ f, D.Agrees p f (d f)) :
    ∀ f g, f ≠ g → ∀ i j, i ≠ j → u f i → u f j → u g i → u g j →
      ∀ x y, u f x → u g y → x ≠ i → x ≠ j → y ≠ i → y ≠ j →
        Cell.turn (d f (p i)) (d f (p j)) (d f (p x)) *
          Cell.turn (d g (p i)) (d g (p j)) (d g (p y)) < 0 := by
  intro f g n i j ne fi fj gi gj x y fx gy xi xj yi yj
  have ij := (h.shared f g i j n ne fi fj gi gj).1
  have t := D.opposite n ij fi fj gi gj
  rw [ok f _ _ x ij fi fj fx xi xj,ok g _ _ y ij gi gj gy yi yj] at t
  rcases (turn_ne h (rigid f) ij fi fj fx xi xj).lt_or_gt with l|l
  · exact mul_neg_of_neg_of_pos l (of_not_not fun k => l.not_gt (t.mpr k))
  exact mul_neg_of_pos_of_neg l
    (lt_of_le_of_ne (le_of_not_gt (t.mp l)) (turn_ne h (rigid g) ij gi gj gy yi yj))

end VertexDecision.Direction
