import VertexDecision.DiskShortRoofJunction

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Cap.Links
variable {D E : Type} {m : Dock D E} {M B : ℝ} {t' : D → ℝ} {N : ℕ}
    {u v w : End E} {d f : D}

variable {U : Type} [Fintype D]

variable (m : Dock D E) (slot : End E → Index) (A : StrictTree.Tree U)
local notation "Lane" => Deck U E D


def floorAdj (A : StrictTree.Tree U) : Start U → Start U → Prop
  | .inl u, .inl v => A.adj u v
  | .inl u, .inr _ => u = A.root
  | .inr _, .inl v => v = A.root
  | .inr _, .inr _ => False

theorem floor_match (i j : Start U) :
    (tree m slot A).adj (.inl (coreStart m.s i)) (.inl (coreStart m.s j)) ↔ floorAdj A i j := by
  rcases i with u|(_|_) <;> rcases j with v|(_|_) <;>
    simp [floorAdj,StrictTree.Tree.adj,coreStart,tree,VertexDecision.Shell.firstWall,
      VertexDecision.Shell.filler,stem,eq_comm]

theorem extra (i : CoreFace U E) {e : E} (h : e ≠ m.s) :
    ¬ (tree m slot A).adj (.inl i) (.inl (VertexDecision.Shell.filler e)) := by
  have a : ∀ u : CoreFace U E, stem m slot A (.inl u) ≠ .inl (VertexDecision.Shell.filler e) := by
    rintro (u|(_|v))
    · simp [stem,VertexDecision.Shell.filler]
    · simp [stem,VertexDecision.Shell.filler]
    rw [stem]
    split <;> simp [VertexDecision.Shell.filler]
  rintro (⟨_,eq⟩|⟨_,eq⟩)
  · exact a i eq
  change stem m slot A (.inl (.inr (some e))) = .inl i at eq
  rw [stem,ite_eq_right h] at eq
  contradiction

omit [Fintype D] in
theorem floor_inj (e : E) : Function.Injective (coreStart (U:=U) e) := by
  rintro (i|(_|_)) (j|(_|_)) h <;>
    simp_all [coreStart,VertexDecision.Shell.firstWall,VertexDecision.Shell.filler]

end VertexDecision.DiskSection.ShortBand.Profile.Roof
