import Std

namespace SingleCut

inductive Reach {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl (a : α) : Reach R a a
  | step {a b c : α} : R a b → Reach R b c → Reach R a c

namespace Reach
variable {α : Type} {R : α → α → Prop} {a b c : α}

theorem single (e : R a b) : Reach R a b := .step e (.refl _)

theorem trans (p : Reach R a b) (q : Reach R b c) : Reach R a c := by
  induction p with
  | refl => exact q
  | step e _ ih => exact .step e (ih q)

theorem reverse (sym : ∀ {x y}, R x y → R y x) (p : Reach R a b) : Reach R b a := by
  induction p with
  | refl => exact .refl _
  | step e _ ih => exact ih.trans (single (sym e))

theorem lift {β : Type} {S : β → β → Prop} (f : α → β)
    (h : ∀ {x y}, R x y → Reach S (f x) (f y)) (p : Reach R a b) :
    Reach S (f a) (f b) := by
  induction p with
  | refl => exact .refl _
  | step e _ ih => exact (h e).trans ih

end Reach

def Flip {ι : Type} (legal : (ι → Bool) → Prop) (a b : ι → Bool) : Prop :=
  legal a ∧ legal b ∧ ∃ i, a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j

end SingleCut
