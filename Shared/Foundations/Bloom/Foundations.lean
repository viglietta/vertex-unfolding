import Init

namespace Bloom

universe u v
variable {V : Type u}

inductive Walk (R : V → V → Prop) : V → V → Prop where
  | stay (x : V) : Walk R x x
  | step {x y z : V} (e : R x y) (tail : Walk R y z) : Walk R x z

def Undirected (R : V → V → Prop) (x y : V) : Prop :=
  x = y ∨ R x y ∨ R y x

theorem liftWalk {R S : V → V → Prop} (h : ∀ x y, R x y → S x y)
    {a b : V} (w : Walk R a b) : Walk S a b := by
  induction w with
  | stay x => exact Walk.stay x
  | step e _ ih => exact Walk.step (h _ _ e) ih

theorem transport {R : V → V → Prop} (P : V → Prop)
    (h : ∀ x y, R x y → (P x ↔ P y))
    {a b : V} (w : Walk R a b) : P a ↔ P b := by
  induction w with
  | stay _ => exact Iff.rfl
  | step e _ ih => exact Iff.trans (h _ _ e) ih

section Sink

variable {R : V → V → Prop} {t : V}

theorem basinEdge
    (det : ∀ x y z, R x y → R x z → y = z)
    (sink : ∀ y, ¬ R t y)
    {x y : V} (e : R x y) : Walk R x t ↔ Walk R y t := by
  constructor
  · intro w
    cases w with
    | stay => exact False.elim (sink _ e)
    | step f tail =>
      have eq := det _ _ _ e f
      cases eq
      exact tail
  · intro w
    exact Walk.step e w

theorem forgetDirection
    (det : ∀ x y z, R x y → R x z → y = z)
    (sink : ∀ y, ¬ R t y)
    (s : V) : Walk (Undirected R) s t ↔ Walk R s t := by
  constructor
  · intro w
    have h : ∀ x y, Undirected R x y → (Walk R x t ↔ Walk R y t) := by
      intro x y step
      cases step with
      | inl eq =>
        cases eq
        exact Iff.rfl
      | inr dirs =>
        cases dirs with
        | inl e => exact basinEdge det sink e
        | inr e => exact (basinEdge det sink e).symm
    exact (transport (fun x => Walk R x t) h w).mpr (Walk.stay t)
  · intro w
    exact liftWalk (fun _ _ e => Or.inr (Or.inl e)) w

end Sink

section Contact

variable {M : Type u} {I : Type v}

def Nested (le : I → I → Prop) (C : I → M → M → Prop) : Prop :=
  ∀ a b, le a b → ∀ p q, C b p q → C a p q

theorem acrossJoin
    {le : I → I → Prop} {C D : I → M → M → Prop}
    {a stop start b : I} (hc : Nested le C) (hd : Nested le D)
    (ha : le a stop) (hb : le start b)
    (join : ∀ p q, C stop p q ↔ D start p q) :
    ∀ p q, D b p q → C a p q := by
  intro p q e
  exact hc a stop ha p q ((join p q).mpr (hd start b hb p q e))

end Contact

end Bloom

