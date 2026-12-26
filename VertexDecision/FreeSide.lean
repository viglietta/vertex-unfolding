import VertexDecision.PlateSurface

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline DiskSection Variants FrameRecover
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 700000

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)

omit [Fintype R] in
theorem free_side : ∃ x, (∀ i, A.pin i ≠ x) ∧ ∀ i, A.pin i ≠ A.along x := by
  by_contra! bad
  obtain ⟨P,_⟩ := A.ancestry_at A.root
  have first (u : U) : ∃ i, A.owner (A.pin i) = u := by
    by_cases t : ∃ i, A.pin i = P.entry u
    · obtain ⟨i,h⟩ := t
      exact ⟨i,by rw [h,P.host]⟩
    obtain ⟨i,h⟩ := bad (P.entry u) (not_exists.mp t)
    exact ⟨i,by rw [h,A.stays,P.host]⟩
  choose a ha using first
  have second (u : U) : ∃ i, A.owner (A.pin i) = u ∧ i ≠ a u := by
    by_cases t : ∃ i, A.pin i = A.along (A.pin (a u))
    · obtain ⟨i,h⟩ := t
      refine ⟨i,by rw [h,A.stays,ha],?_⟩
      intro e
      subst i
      exact A.plates.next_ne _ h.symm
    obtain ⟨i,h⟩ := bad (A.along (A.pin (a u))) (not_exists.mp t)
    refine ⟨i,by rw [h,A.stays,A.stays,ha],?_⟩
    intro e
    subst i
    exact A.long _ h.symm
  choose b hb using second
  let f : U × Bool → K ⊕ K := fun z => if z.2 then a z.1 else b z.1
  have own (u : U) (x : Bool) : A.owner (A.pin (f (u,x))) = u := by
    cases x
    · exact (hb u).1
    exact ha u
  have inj : Function.Injective f := by
    rintro ⟨u,x⟩ ⟨v,y⟩ e
    have eq := (own u x).symm.trans ((congrArg (fun i => A.owner (A.pin i)) e).trans (own v y))
    subst v
    cases x <;> cases y
    · rfl
    · exact ((hb u).2 e).elim
    · exact ((hb u).2 e.symm).elim
    rfl
  have card := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_sum] at card
  have eq := A.graph.tree_card (A.owner A.root) A.tree
  omega

omit [Fintype U] [Fintype K] [Fintype R] in
theorem unpinned : ∀ x (_l : ∀ i, A.pin i ≠ x) (r : ∀ i, A.pin i ≠ A.along x),
    ∀ i, (A.withRoot (A.along x) r).pin i ≠ (A.withRoot (A.along x) r).plates.start := by
  intro x l r i
  change A.pin i ≠ A.along.symm (A.along x)
  rw [Equiv.symm_apply_apply]
  exact l i

variable {A} {w : U → ℝ} {δ : ℝ → ℝ} {X : ℝ → A.Bottom → V2} {p : ℝ → A.Bottom → V3}

omit [Fintype U] [Fintype K] [Fintype R] in
theorem UprightFamily.change_root (h : A.UprightFamily X p δ w) (x : R)
    (r : ∀ i, A.pin i ≠ x) : (A.withRoot x r).UprightFamily X p δ w := by
  refine ⟨⟨h.drawing.side,h.drawing.separate⟩,h.chart,h.spatial,h.varies,h.limit,h.span,h.gap,?_,h.exact⟩
  filter_upwards [h.valid] with d q
  cases q with
  | mk z a b c e f =>
    exact ⟨⟨z.side,z.separate⟩,a,b,c,e,f⟩

end
end VertexDecision.Cap.Pins
