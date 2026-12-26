import VertexDecision.FlagCount

noncomputable section
namespace VertexDecision
open scoped Classical

def Few {A : Type} (p : A → Prop) (n : ℕ) :=
  ∃ s : Finset A, s.card ≤ n ∧ ∀ a, p a → a ∈ s

namespace Few
variable {A B : Type} {p q : A → Prop} {r : B → Prop} {n m : ℕ}

theorem weaken (a : Few p n) (e : n ≤ m) : Few p m := by
  obtain ⟨s,k,h⟩ := a
  exact ⟨s,k.trans e,h⟩

theorem of_imp (a : Few p n) (e : ∀ x, q x → p x) : Few q n := by
  obtain ⟨s,k,h⟩ := a
  exact ⟨s,k,fun x t => h x (e x t)⟩

theorem map (a : Few p n) (f : A → B) (e : ∀ y, r y → ∃ x, p x ∧ f x = y) : Few r n := by
  obtain ⟨s,k,h⟩ := a
  refine ⟨s.image f,Finset.card_image_le.trans k,?_⟩
  intro y t
  obtain ⟨x,i,rfl⟩ := e y t
  exact Finset.mem_image.mpr ⟨x,h x i,rfl⟩

theorem fiber (a : Few p n) (f : B → A) (e : ∀ y, r y → p (f y))
    (b : ∀ x, Few (fun y => r y ∧ f y = x) m) : Few r (n*m) := by
  obtain ⟨s,k,h⟩ := a
  choose v d g using b
  refine ⟨s.biUnion v,?_,fun y t => Finset.mem_biUnion.mpr ⟨_,h _ (e y t),g _ y ⟨t,rfl⟩⟩⟩
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (fun x (_ : x ∈ s) => d x)).trans
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ k

theorem inject (a : Few p n) (f : B → A) (e : ∀ y, r y → p (f y))
    (b : ∀ x y, r x → r y → f x = f y → x = y) : Few r n := by
  have step (x : A) : Few (fun y => r y ∧ f y = x) 1 := by
    by_cases g : ∃ y, r y ∧ f y = x
    · obtain ⟨y,h,rfl⟩ := g
      exact ⟨{y},by simp,fun z t => Finset.mem_singleton.mpr (b z y t.1 h t.2)⟩
    · exact ⟨∅,by simp,fun y t => (g ⟨y,t⟩).elim⟩
  simpa using a.fiber f e step

theorem either (a : Few p n) (b : Few q m) : Few (fun x => p x ∨ q x) (n+m) := by
  obtain ⟨s,k,h⟩ := a
  obtain ⟨t,d,g⟩ := b
  exact ⟨s ∪ t,(Finset.card_union_le s t).trans (Nat.add_le_add k d),
    fun x z => Finset.mem_union.mpr (z.imp (h x) (g x))⟩

theorem split {s : A ⊕ B → Prop}
    (a : Few (fun x => s (.inl x)) n) (b : Few (fun x => s (.inr x)) m) : Few s (n+m) := by
  obtain ⟨l,k,h⟩ := a
  obtain ⟨t,d,g⟩ := b
  refine ⟨l.disjSum t,by rw [Finset.card_disjSum]; exact Nat.add_le_add k d,?_⟩
  rintro (x|x) z
  · exact Finset.inl_mem_disjSum.mpr (h x z)
  · exact Finset.inr_mem_disjSum.mpr (g x z)

theorem none (h : ∀ x, ¬p x) : Few p 0 :=
  ⟨∅,le_rfl,fun x a => (h x a).elim⟩

theorem one (h : ∀ x y, p x → p y → x=y) : Few p 1 := by
  by_cases g : ∃ x, p x
  · obtain ⟨x,k⟩ := g
    exact ⟨{x},by simp,fun y b => Finset.mem_singleton.mpr (h y x b k)⟩
  · exact (none (fun y b => g ⟨y,b⟩)).weaken (by decide)

theorem two (a b : A) (h : ∀ x, p x → x=a ∨ x=b) : Few p 2 :=
  ⟨{a,b},(Finset.card_insert_le _ _).trans (by simp),fun x e => by simpa using h x e⟩

theorem total [Fintype A] (p : A → Prop) : Few p (Fintype.card A) :=
  ⟨Finset.univ,le_rfl,fun a _ => Finset.mem_univ a⟩

theorem mass [Fintype A] : Few p n ↔ Flags.mass p ≤ n := by
  constructor
  · rintro ⟨s,k,h⟩
    let f (x : {x // p x}) : s := ⟨x.val,h _ x.property⟩
    exact (Fintype.card_le_of_injective f
      (fun x y e => Subtype.ext (congrArg (fun z : s => z.val) e))).trans
      ((Fintype.card_coe s).le.trans k)
  · intro h
    exact ((total (fun _ : {x // p x} => True)).map Subtype.val
      (fun y t => ⟨⟨y,t⟩,trivial,rfl⟩)).weaken h

end Few
end VertexDecision
