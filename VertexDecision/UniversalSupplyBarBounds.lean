import VertexDecision.UniversalSupplyPair
import VertexDecision.RetreatTurn

namespace VertexDecision.Universal.Supply.Bank
open Flare
open VertexDecision.Universal.Bar (Node localPoint)
open VertexDecision.Universal.Bar.Node
open SocketBlock (corners)

structure Box where
  x0 : ℤ
  x1 : ℤ
  y0 : ℤ
  y1 : ℤ

def box (x y : ℤ) (r : ℤ) : Box :=
  ⟨8*x-r,8*x+r,8*y-r,8*y+r⟩

def row (i : ℕ) : Box :=
  if i < 6 then box (i+1) (-8) (if i%2 = 0 then 1 else 7)
  else if i < 14 then box 6 (i-13 : ℤ) (if i%2 = 0 then 1 else 7)
  else if i < 17 then box (19-i : ℤ) 0 (if i%2 = 0 then 1 else 7)
  else ⟨0,23,-16,16⟩

def Box.mirror (b : Bool) (k : Box) : Box :=
  if b then ⟨-k.x1,-k.x0,k.y0,k.y1⟩ else k

def Box.flip (b : Bool) (k : Box) : Box :=
  if b then ⟨k.x0,k.x1,-k.y1,-k.y0⟩ else k

def rect : Node → Box
  | stem => box 0 (-10) 7
  | inlet => box 0 (-9) 1
  | fork => box 0 (-8) 7
  | arm b i => (row i.val).mirror b

def contains (a : Box) (p : XY) := 1250000*a.x0 ≤ p.1 ∧ p.1 ≤ 1250000*a.x1 ∧
    1250000*a.y0 ≤ p.2 ∧ p.2 ≤ 1250000*a.y1

def clear (a b : Box) := a.x1 ≤ b.x0 ∨ b.x1 ≤ a.x0 ∨ a.y1 ≤ b.y0 ∨ b.y1 ≤ a.y0

def outer (a : Box) := a.x1 ≤ -8 ∨ 8 ≤ a.x0 ∨ a.y1 ≤ -8

instance (a : Box) (p : XY) : Decidable (contains a p) := by unfold contains; infer_instance
instance (a b : Box) : Decidable (clear a b) := by unfold clear; infer_instance
instance (a : Box) : Decidable (outer a) := by unfold outer; infer_instance

theorem bounds (b : Bool) (i : Node) : ∀ p ∈ SocketBlock.corners b i, contains ((rect i).flip b) p := by
  cases b <;> cases i with
  | arm s j => cases s <;> fin_cases j <;> decide
  | _ => decide

theorem separated (i j : Node) (h : i ≠ j) : clear (rect i) (rect j) := by
  revert j
  cases i with
  | arm s k => cases s <;> fin_cases k <;> decide +kernel
  | _ => decide +kernel

theorem classifies (i : Node) : -88 ≤ (rect i).y0 ∧ (rect i).y1 ≤ 16 ∧
    (outer (rect i) ∨ i = arm true 17 ∨ i = arm false 17) := by
  revert i
  decide +kernel

noncomputable section
variable {x : V2} {a : Box} {p : XY}

def Inside (a : Box) (x : V2) := (a.x0:ℝ) ≤ 8*x.1 ∧ 8*x.1 ≤ a.x1 ∧
    (a.y0:ℝ) ≤ 8*x.2 ∧ 8*x.2 ≤ a.y1

theorem inside (h : contains a p) : Inside a (localPoint p) := by
  have g : (1250000:ℝ)*a.x0 ≤ p.1 ∧ (p.1:ℝ) ≤ 1250000*a.x1 ∧
      (1250000:ℝ)*a.y0 ≤ p.2 ∧ (p.2:ℝ) ≤ 1250000*a.y1 := by
    unfold contains at h
    exact_mod_cast h
  simp only [Inside,localPoint]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem flip_clear (b : Bool) (i j : Node) (h : i ≠ j) :
    clear ((rect i).flip b) ((rect j).flip b) := by
  have k := separated i j h
  cases b
  · exact k
  simp [Box.flip,clear] at k ⊢
  tauto

end
end VertexDecision.Universal.Supply.Bank
