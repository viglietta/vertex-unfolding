import VertexDecision.NarrowFork
import VertexDecision.Perimeter

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

abbrev Mode := Option Bool

def pin : V2 := (0,-7/8)

def start (δ : ℝ) : Mode → V2
  | none => pin
  | some b => Narrow.side δ b 0

def finish (δ : ℝ) : Mode → V2
  | none => pin
  | some b => Narrow.side δ b 3

def part (δ : ℝ) : Mode → List V2
  | none => [pin]
  | some b => [Narrow.side δ b 0,Narrow.side δ b 1,Narrow.side δ b 2,Narrow.side δ b 3]

def turn (p : V2) : V2 := (-p.2,p.1)

def tile (δ : ℝ) (a b c e : Mode) : List V2 :=
  part δ a ++ ((part δ b).map turn ++
    ((part δ c).map (turn ∘ turn) ++ (part δ e).map (turn ∘ turn ∘ turn)))

def region (δ : ℝ) (a b c e : Mode) := Lock.Plate.corners (tile δ a b c e)

def band (z : V2) := -9/40 ≤ z.1 ∧ z.1 ≤ 9/40 ∧ -7/8 ≤ z.2 ∧ z.2 ≤ -874/1000

structure Small (δ : ℝ) : Prop where
  pos : 0 < δ
  cap : δ ≤ 1/10000

variable {δ : ℝ} {a b c e : Option Bool} {x y z : V2}

theorem center (δ : ℝ) (a : Mode) : pin ∈ part δ a := by
  rcases a with _|(_|_) <;> norm_num [part,pin,Narrow.side,Narrow.profile,Fin.reduceSub]

theorem head (δ : ℝ) (a : Mode) : (part δ a).head? = some (start δ a) := by
  cases a <;> rfl

theorem fourth (z : V2) : turn (turn (turn (turn z))) = z := by simp [turn]

theorem mem : z ∈ region δ a b c e ↔ z ∈ part δ a ∨
    (∃ p ∈ part δ b, turn p = z) ∨ (∃ p ∈ part δ c, turn (turn p) = z) ∨
    (∃ p ∈ part δ e, turn (turn (turn p)) = z) := by
  simp [region,tile,Lock.Plate.corners]

theorem rotate (h : z ∈ region δ b c e a) : turn z ∈ region δ a b c e := by
  rw [mem] at h ⊢
  rcases h with h|⟨p,h,rfl⟩|⟨p,h,rfl⟩|⟨p,h,rfl⟩
  · exact Or.inr (.inl ⟨_,h,rfl⟩)
  · exact Or.inr (.inr (.inl ⟨_,h,rfl⟩))
  · exact Or.inr (.inr (.inr ⟨_,h,rfl⟩))
  exact Or.inl (fourth _ ▸ h)

theorem unturn (h : z ∈ region δ a b c e) :
    ∃ p ∈ region δ b c e a, turn p = z :=
  ⟨_,rotate (rotate (rotate h)),fourth z⟩

theorem marked (δ : ℝ) (a b c e : Mode) : pin ∈ region δ a b c e :=
  mem.mpr (.inl (center _ _))

theorem sides (δ : ℝ) (a b c e : Mode) :
    (tile δ a b c e).length = 4 + 3 *
      (a.isSome.toNat + b.isSome.toNat + c.isSome.toNat + e.isSome.toNat) := by
  cases a <;> cases b <;> cases c <;> cases e <;> rfl

end VertexDecision.Universal.Regular
