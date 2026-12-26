import Flare.Surface

noncomputable section
namespace VertexDecision
open Flare Relation
open scoped Classical

variable {V F : Type}

structure Direction (u : F → V → Prop) (a : V → V → Prop) where
  forward : F → V → V → Prop
  reverse : ∀ {f i j}, a i j → u f i → u f j → (forward f i j ↔ ¬ forward f j i)
  opposite : ∀ {f g i j}, f ≠ g → a i j → u f i → u f j → u g i → u g j →
    (forward f i j ↔ ¬ forward g i j)
  through : ∀ {f i j k}, j ≠ k → a i j → a i k → u f i → u f j → u f k →
    (forward f i j ↔ ¬ forward f i k)

namespace Direction
variable {u : F → V → Prop} {a : V → V → Prop}

def flip (D : Direction u a) : Direction u a where
  forward f i j := ¬ D.forward f i j
  reverse h x y := not_congr (D.reverse h x y)
  opposite h p x y z t := not_congr (D.opposite h p x y z t)
  through h p q x y z := not_congr (D.through h p q x y z)

variable [Fintype V] [Fintype F] {s : F → V3 → Prop} {p : V → V3}
  (h : PolyhedralSphere s p u a)

include h

theorem third {f : F} {i : V} (fi : u f i) (j : V) :
    ∃ k, a i k ∧ u f k ∧ k ≠ i ∧ k ≠ j := by
  obtain ⟨x,y,n,e⟩ := h.twoSides i f fi
  have t (k : V) (b : k = x ∨ k = y) (c : k ≠ j) : a i k ∧ u f k ∧ k ≠ i ∧ k ≠ j :=
    ⟨((e k).mpr b).1,((e k).mpr b).2,fun d => h.simple i (d ▸ ((e k).mpr b).1),c⟩
  by_cases m : x = j
  · exact ⟨y,t _ (.inr rfl) (m ▸ n.symm)⟩
  exact ⟨x,t _ (.inl rfl) m⟩

theorem dual_induction {P : F → Prop} {f : F} (base : P f)
    (step : ∀ x y i j, a i j → u x i → u x j → u y i → u y j → P x → P y) :
    ∀ g, P g := by
  have atPoint (i : V) (x y : F) (hx : u x i) (hy : u y i) (b : P x) : P y := by
    let Q : F ⊕ V → Prop := Sum.elim P (fun j => ∀ z, u z i → u z j → P z)
    have r : ∀ n, ReflTransGen (linkEdges u a i) (.inl x) n → Q n := by
      intro n w
      induction w with
      | refl => exact b
      | @tail m n _ e ih =>
        cases m <;> cases n
        · exact False.elim e
        · exact fun z ui uj => step _ _ _ _ e.2.1 e.1 e.2.2 ui uj ih
        · exact ih _ e.1 e.2.2
        · exact False.elim e
    exact r _ (h.links i (.inl x) (.inl y) hx hy)
  obtain ⟨i,m⟩ := h.occupied f
  have move (j : V) (w : ReflTransGen a i j) : ∀ y, u y j → P y := by
    induction w with
    | refl => exact fun y t => atPoint i f y m t base
    | @tail k l _ e ih =>
      obtain ⟨x,_,_,r⟩ := h.closed k l e
      have q := (r x).mpr (.inl rfl)
      exact fun y t => atPoint l x y q.2 t (ih x q.1)
  intro g
  obtain ⟨j,m⟩ := h.occupied g
  exact move j (h.connected i j) g m

end Direction
end VertexDecision
