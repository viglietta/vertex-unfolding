import Flare.Plane
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

noncomputable section
namespace Flare
open Relation

abbrev V3 := ℝ × ℝ × ℝ
def dot3 (p q : V3) := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2
def sq3 (p : V3) := dot3 p p
def Wide3 (B : ℝ) (p u v : V3) : Prop :=
  let a := u - p
  let b := v - p
  dot3 a b < 0 ∧ 49 * (sq3 a * sq3 b) < 64 * (dot3 a b)^2 ∧
  (100 * B)^2 * sq3 (b - a) < sq3 a * sq3 b - (dot3 a b)^2

variable {F C D S : Type}
def Inside (f : V3 → Prop) (place : V3 → V2) (x : V2) : Prop :=
  ∃ p u v, f p ∧ f u ∧ f v ∧
    (dot2 (place u - place p) (place v - place p))^2 <
      sq2 (place u - place p) * sq2 (place v - place p) ∧
    OpenTriangle (place p) (place u) (place v) x

structure Layout (face : F → V3 → Prop) where
  atPt : F → V3 → V2
  rigid : ∀ f p q, face f p → face f q → sq2 (atPt f p - atPt f q) = sq3 (p - q)
  disjoint : ∀ f g x, Inside (face f) (atPt f) x → Inside (face g) (atPt g) x → f = g

namespace Layout
variable {face : F → V3 → Prop} (L : Layout face)
def joint (f g : F) : Prop :=
  ∃ p, face f p ∧ face g p ∧ L.atPt f p = L.atPt g p
theorem reverse {f g : F} (h : L.joint f g) : L.joint g f := by
  obtain ⟨p, a, b, e⟩ := h
  exact ⟨p, b, a, e.symm⟩
def pieces (k : ℕ) : Prop :=
  ∃ color : F → Fin k, ∀ f g, color f = color g → ReflTransGen L.joint f g
end Layout

abbrev Face (C D S : Type) := C ⊕ (D × S)
structure Bounds [Fintype C] (face : Face C D S → V3 → Prop) where
  diameter : ℝ
  radius : ℝ
  pos : 0 < diameter
  big : 2 * Fintype.card C * diameter ≤ radius
  radius_pos : 0 < radius
  small : ∀ c p q, face (.inl c) p → face (.inl c) q → sq3 (p - q) ≤ diameter^2
  separate : ∀ d e s t p, face (.inr (d,s)) p → face (.inr (e,t)) p → d = e
  spread : ∀ c d s p, face (.inl c) p → face (.inr (d,s)) p →
    ∃ u v, face (.inr (d,s)) u ∧ face (.inr (d,s)) v ∧ Wide3 radius p u v

end Flare
