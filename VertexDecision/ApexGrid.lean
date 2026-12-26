import VertexDecision.Ridge

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Separation
open scoped Classical

variable {I J : Type} {n : ℕ}

def Vertical (g : Fin n → V3) :=
  (∀ i j, xy (g i) = xy (g j)) ∧ Function.Injective (fun i => (g i).2.2)

theorem Vertical.avoid [Fintype J] {g : Fin n → V3} (v : Vertical g)
    (L : J → Form) (p : ∀ j, (L j).c ≠ 0) (k : Fintype.card J < n) :
    ∃ i, ∀ j, (L j).atPt (g i) ≠ 0 := by
  by_contra! e
  choose f h using e
  have inj : Function.Injective f := by
    intro i j eq
    have a := h i
    rw [eq] at a
    obtain ⟨l,r⟩ := Prod.mk.inj (v.1 i j)
    have s : (L (f j)).atPt (g i) - (L (f j)).atPt (g j) =
        (L (f j)).c * ((g i).2.2 - (g j).2.2) := by
      change (g i).1 = (g j).1 at l
      change (g i).2.1 = (g j).2.1 at r
      simp only [Form.atPt,l,r]
      ring
    rw [a,h j,sub_self] at s
    exact v.2 (sub_eq_zero.mp ((mul_eq_zero.mp s.symm).resolve_left (p _)))
  have no := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at no
  exact k.not_ge no

variable [Fintype I] [Fintype J]

theorem choose_grid (frame : I → Fin n → Frame) (L : J → Form)
    (k : 3*Fintype.card I + Fintype.card J < n)
    (axial : ∀ i, Vertical (fun j => (frame i j).D))
    (inside : ∀ i j, (frame i j).Internal) (graph : ∀ j, (L j).c ≠ 0) :
    ∃ a : I → Fin n,
      (∀ i j, (L j).atPt (frame i (a i)).D ≠ 0) ∧
      ∀ i j, i ≠ j → Skew (frame i (a i)) (frame j (a j)) ∨
        Skew (frame j (a j)) (frame i (a i)) := by
  have partials (S : Finset I) : ∃ a : I → Fin n,
      (∀ i ∈ S, ∀ j, (L j).atPt (frame i (a i)).D ≠ 0) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Skew (frame i (a i)) (frame j (a j)) ∨
        Skew (frame j (a j)) (frame i (a i)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0,by omega⟩,by simp,by simp⟩
    | @insert i S hs ih =>
      obtain ⟨a,p,q⟩ := ih
      let B : (Fin 3 × I) ⊕ J → Form := Sum.elim (fun e => (frame e.2 (a e.2)).ridge e.1) L
      have ok : ∀ j, (B j).c ≠ 0 := by
        rintro (⟨z,t⟩|j)
        · exact Frame.ridge_graph _ (inside t (a t)) z
        exact graph j
      have m : Fintype.card ((Fin 3 × I) ⊕ J) < n := by simpa using k
      obtain ⟨r,hr⟩ := (axial i).avoid B ok m
      let c : I → Fin n := Function.update a i r
      have ci : c i = r := Function.update_self ..
      have cs (j) (u : j ∈ S) : c j = a j :=
        Function.update_of_ne (show j ≠ i from fun e => hs (e ▸ u)) _ _
      have skew (j : I) (u : j ∈ S) : Skew (frame j (c j)) (frame i (c i)) := by
        rw [ci,cs j u]
        exact fun z => hr (.inl (z,j))
      refine ⟨c,?_,?_⟩
      · intro t e j
        rcases Finset.mem_insert.mp e with rfl|e
        · rw [ci]
          exact hr (.inr j)
        rw [cs t e]
        exact p t e j
      · intro t e j u ne
        rcases Finset.mem_insert.mp e with et|et <;> rcases Finset.mem_insert.mp u with ej|ej
        · exact (ne (et.trans ej.symm)).elim
        · rw [et]; exact .inr (skew j ej)
        · rw [ej]; exact .inl (skew t et)
        rw [cs t et,cs j ej]
        exact q t et j ej ne
  obtain ⟨a,p,q⟩ := partials Finset.univ
  exact ⟨a,fun i => p i (Finset.mem_univ i),fun i j => q i (Finset.mem_univ i) j (Finset.mem_univ j)⟩

end VertexDecision.Cap.Patch
