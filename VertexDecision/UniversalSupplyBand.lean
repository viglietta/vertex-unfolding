import VertexDecision.UniversalSupplyTurn

noncomputable section
namespace VertexDecision.Universal.Supply
open Flare Trace Trace.Build
open VertexDecision.Universal.Lattice (Member)

def band (a b c : V2) (d : ℝ) : Member → V2 → Prop
  | .top,x => |x.1-a.1| ≤ d ∧ a.2 ≤ x.2
  | .first,x => |x.1-a.1| ≤ d ∧ c.2 ≤ x.2 ∧ x.2 ≤ a.2
  | .last,x => |x.1-a.1| ≤ d ∧ b.2 ≤ x.2 ∧ x.2 ≤ c.2
  | .low,x => |x.1-a.1| ≤ d ∧ x.2 ≤ b.2
  | .upperKey,x => a.1+d ≤ x.1
  | .lowerKey,x => x.1 ≤ a.1-d

def level : Member → ℕ
  | .lowerKey => 0
  | .low => 1
  | .last => 2
  | .first => 3
  | .top => 4
  | .upperKey => 5

theorem level_distinct {i j : Member} (e : i ≠ j) : level i ≠ level j := by
  cases i <;> cases j <;> first | contradiction | decide

def order (i j : Member) (x : V2) :=
  if i = .lowerKey ∨ j = .upperKey then x.1 else x.2

variable {i j : Member} {a b c x y : V2} {d : ℝ}

theorem ordered (p : 0 < d) (l : b.2 < c.2) (h : c.2 < a.2)
    (e : level i < level j) (u : band a b c d i x) (v : band a b c d j y) :
    order i j x ≤ order i j y := by
  cases i <;> cases j <;> simp [level] at e
  all_goals simp [order,band,abs_le] at u v ⊢
  all_goals linarith

theorem sorted (p : 0 < d) (l : b.2 < c.2) (h : c.2 < a.2)
    (e : level i < level j) {A B : Set V2}
    (r : ∀ x ∈ A, band a b c d i x) (s : ∀ y ∈ B, band a b c d j y) :
    Disjoint (interior (convexHull ℝ A)) (interior (convexHull ℝ B)) := by
  rw [screen_iff]
  let n : V2 := if i = .lowerKey ∨ j = .upperKey then (1,0) else (0,1)
  have proj (w : V2) : dot2 n w = order i j w := by
    unfold n order
    split <;> simp [dot2]
  have unit : sq2 n = 1 := by unfold n; split <;> norm_num [sq2,dot2]
  refine ⟨n,unit,.inr (.inr ?_)⟩
  intro x hx y hy
  rw [proj,proj]
  exact ordered p l h e (r _ hx) (s _ hy)

theorem disjoint (p : 0 < d) (l : b.2 < c.2) (h : c.2 < a.2)
    (e : i ≠ j) {A B : Set V2}
    (r : ∀ x ∈ A, band a b c d i x) (s : ∀ y ∈ B, band a b c d j y) :
    Disjoint (interior (convexHull ℝ A)) (interior (convexHull ℝ B)) := by
  rcases lt_or_gt_of_ne (level_distinct e) with x|x
  · exact sorted p l h x r s
  exact (sorted p l h x s r).symm

end VertexDecision.Universal.Supply
