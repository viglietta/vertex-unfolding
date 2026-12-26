import VertexDecision.KeptRoots

noncomputable section
namespace VertexDecision.Branches
open Flare Relation Cap DiskSection
open scoped Classical

theorem transfer_kept {A B : Type} {f : A → V3 → Prop} {g : B → V3 → Prop}
    (e : A ≃ B) (eq : ∀ a, g (e a) = f a) (d : Development g) (h : d.connected) :
    ∃ c : Development f, c.connected ∧ Carries d c := by
  have j : ∀ a b, d.retained (e a) (e b) →
      ∃ p, f a p ∧ f b p ∧ d.place (e a) p = d.place (e b) p := by
    intro a b t
    rw [← eq a,← eq b]
    exact d.contact _ _ t
  refine ⟨⟨d.place ∘ e,?_,?_,fun a b => d.retained (e a) (e b),j⟩,?_,?_⟩
  · intro a x y
    rw [← eq a]
    exact d.rigid _ _ _
  · intro a b ne
    rw [← eq a,← eq b]
    exact d.apart _ _ (e.injective.ne ne)
  · intro a b
    change ReflTransGen (fun a b => d.retained (e a) (e b)) a b
    have path := ReflTransGen.lift (p := fun a b => d.retained (e a) (e b))
      e.symm (fun x y t => by simpa [Function.onFun] using t) _ _ (h (e a) (e b))
    simpa [Function.onFun] using path

  · apply Carries.of_map e.symm id
    · intro i
      rw [← eq,e.apply_symm_apply]
    intro i x
    change d.place (e (e.symm i)) x = d.place i x
    rw [e.apply_symm_apply]

theorem Family.transfer_kept {A : Type} [Finite A] {f : A → V3 → Prop} {g : Family}
    (sizes : Nat.card g.I ≤ Nat.card A) (inj : Function.Injective f)
    (cover : ∀ a, g.owns (f a)) (d : Development g.shape) (h : d.connected) :
    ∃ c : Development f, c.connected ∧ Carries d c := by
  choose e labels using cover
  have one : Function.Injective e := by
    intro a b t
    apply inj
    rw [← labels a,← labels b,t]
  let _ := g.finite
  have onto := one.bijective_of_nat_card_le sizes
  exact Branches.transfer_kept (Equiv.ofBijective e onto) labels d h


namespace Stock
variable {D E U : Type} {m : Stock D E}

theorem Full.transfer_kept [Fintype D] [Fintype E] [Fintype U]
    {w : Shell.Core U E → V3 → Prop} {a : Family} {W : D → V3}
    (h : m.Full (initial w m.s) a W) (count : Fintype.card E + 1 = Fintype.card D)
    (walls : ∀ e, e ≠ m.s → m.wall e = w (Shell.filler e))
    (inj : Function.Injective (m.result w W)) (dev : Development a.shape) (conn : dev.connected) :
    ∃ d : Development (m.result w W), d.connected ∧ Carries dev d := by
  apply Family.transfer_kept _ inj _ dev conn
  · have sizes := h.2.2.2.2
    rw [Nat.card_eq_fintype_card (α := Start U),Nat.card_eq_fintype_card (α := D)] at sizes
    simp only [Start,Fintype.card_sum,Fintype.card_bool] at sizes
    rw [Nat.card_eq_fintype_card (α := Shell.All U E D DiskMap.Panel)]
    simp only [Shell.All,Face,Shell.Core,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,
      DiskMap.count.1]
    omega
  · rintro ((u|(_|e))|⟨d,j,i⟩)
    · exact h.2.2.2.1 (.inl u)
    · exact h.2.2.2.1 (.inr false)
    · by_cases t : e = m.s
      · subst e
        exact h.2.2.2.1 (.inr true)
      · change a.owns (w (Shell.filler e))
        rw [← walls e t]
        exact h.2.2.1 e t
    · cases j
      · exact (h.2.1 d i).1
      · exact (h.2.1 d i).2

end Stock
end VertexDecision.Branches
