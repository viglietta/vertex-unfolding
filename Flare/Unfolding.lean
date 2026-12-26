import Flare.Interior

noncomputable section
namespace Flare
open Relation

variable {F : Type}

def polygon (s : V3 → Prop) (g : V3 → V2) : Set V2 :=
  convexHull ℝ (g '' {p | s p})

structure Development (face : F → V3 → Prop) where
  place : F → V3 → V2
  rigid : ∀ f x y, face f x → face f y →
    sq2 (place f x - place f y) = sq3 (x - y)
  apart : ∀ f g, f ≠ g → Disjoint
    (interior (polygon (face f) (place f))) (interior (polygon (face g) (place g)))
  retained : F → F → Prop
  contact : ∀ f g, retained f g →
    ∃ p, face f p ∧ face g p ∧ place f p = place g p

namespace Development
variable {face : F → V3 → Prop} (D : Development face)

def pieces (k : ℕ) : Prop :=
  ∃ color : F → Fin k, ∀ f g, color f = color g → ReflTransGen D.retained f g

def layout : Layout face where
  atPt := D.place
  rigid := D.rigid
  disjoint := by
    intro f g x h k
    by_contra ne
    exact Set.disjoint_left.mp (D.apart f g ne) (inside_interior h) (inside_interior k)

theorem transfer {k : ℕ} (h : D.pieces k) : D.layout.pieces k := by
  obtain ⟨color,u⟩ := h
  exact ⟨color,fun f g e => ReflTransGen.mono D.contact _ _ (u f g e)⟩

def connected : Prop := ∀ f g, ReflTransGen D.retained f g

theorem one (h : D.connected) : D.pieces 1 := ⟨fun _ => 0, fun f g _ => h f g⟩

end Development
end Flare
