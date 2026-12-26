import VertexDecision.Unpinned

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array
open scoped Classical

set_option synthInstance.maxSize 16384
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s k : ℝ}

theorem branch_card (r : RodKind) (l : Bool) : Fintype.card (Branch r l) ≤ 52 := by
  cases r <;> cases l <;> decide

theorem twig_count (Q : Fin m → Equation (Fin n)) :
    Fintype.card (Twigs Q) ≤ 4992*(n+3*m+1)^2 := by
  unfold Twigs
  rw [Fintype.card_sigma]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun p _ => branch_card p.kind p.left)).trans
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (Tap.count Q)).trans (by exact le_of_eq (by ring))

def panelBudget (L : ℕ) := 2592004992*(L+1)^2

theorem grid_count (Q : Fin m → Equation (Fin n)) :
    Fintype.card (Main Q) ≤ panelBudget (n+3*m) := by
  unfold Main
  rw [Fintype.card_sum]
  apply (Nat.add_le_add (count_tiles _ designs) (twig_count Q)).trans
  generalize n+3*m = k
  unfold panelBudget
  nlinarith

def encodeTag {E : Type} (b : Bool) (d : E ⊕ E) : E × Fin 3 :=
  match d with
  | .inl i => (i,if b then 0 else 1)
  | .inr i => (i,if b then 0 else 2)

def Does (Q : Fin m → Equation (Fin n)) (k : ℝ) (t : Tags (describe Q k)) (i : Dart Q) :=
  (graph Q).endAt i = t.val.1 ∧ socket Q i = .face t.val.2.1

theorem hasDart (Q : Fin m → Equation (Fin n)) (k : ℝ) (t : Tags (describe Q k)) :
    ∃ i, Does Q k t i := by
  apply (filled Q k t.val.1 (.face t.val.2.1)).mp
  obtain ⟨⟨u,w,b⟩,a⟩ := t
  cases b
  · exact a
  · exact Descriptor.owns_bond _ _ a

theorem tag_same {t p : Tags (describe Q k)} {i : Dart Q}
    (x : Does Q k t i) (y : Does Q k p i) (a : t.val.2.2 = p.val.2.2) : t=p :=
  Subtype.ext (Prod.ext (x.1.symm.trans y.1)
    (Prod.ext (Socket.face.inj (x.2.symm.trans y.2)) a))

theorem not_two {t p : Tags (describe Q k)} {i : Edges Q}
    (x : Does Q k t (.inl i)) (y : Does Q k p (.inr i))
    (a : t.val.2.2 = true) (b : p.val.2.2 = true) : False := by
  have h := matching Q k i
  have u : leftFlag Q i = .face t.val.2.1 := x.2
  have v : rightFlag Q i = .face p.val.2.1 := y.2
  have r : (graph Q).left i = t.val.1 := x.1
  have z : (graph Q).right i = p.val.1 := y.1
  rw [u,v,r,z] at h
  have f := t.property
  have g := p.property
  simp only [a,ite_true] at f
  simp only [b,ite_true] at g
  exact h.2.2 (f.trans g.symm)

theorem tag_count (Q : Fin m → Equation (Fin n)) (k : ℝ) :
    Fintype.card (Tags (describe Q k)) ≤ 3 * Fintype.card (Edges Q) := by
  choose f h using hasDart Q k
  let g (t : Tags (describe Q k)) := encodeTag t.val.2.2 (f t)
  have inj : Function.Injective g := by
    intro t p e
    have x := h t
    have y := h p
    unfold g at e
    cases m : f t <;> cases n : f p <;> rw [m,n] at e <;> rw [m] at x <;> rw [n] at y
    all_goals
      simp only [encodeTag,Prod.mk.injEq] at e
      obtain ⟨rfl,eq⟩ := e
      cases a : t.val.2.2 <;> cases b : p.val.2.2 <;> rw [a,b] at eq <;>
        first | contradiction | exact tag_same x y (a.trans b.symm) |
          exact (not_two x y a b).elim | exact (not_two y x b a).elim
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective g inj

end VertexDecision.Trace.Build
