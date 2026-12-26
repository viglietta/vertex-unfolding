import VertexDecision.GridCost
import VertexDecision.Prepared
noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable {j : A.Tile} {sel : Nonroot j → Fin 3}

variable {D X pos} {δ : ℝ → ℝ} {w : U → ℝ} {ε : ℝ} {n : ℕ}

set_option maxRecDepth 4096 in
theorem Built.centers_cost (g : D.Built X pos δ w ε)
    (low : ∀ v, SmallRat2 n (D.low X pos 0 v)) :
    ∃ x, D.Centers X pos x ∧ ∀ i,
      SmallRat2 (512*(n+1)+Fintype.card A.Tile) (x i) := by
  let m := 24*(n+1)
  let W := D.low X pos 0
  have o := StrictBlocks.oriented (A := A) g.limit.neat.blocks.1
  have one (t : A.Tile) : ∃ z, SmallRat2 m z ∧ A.plan.Central W (0,t) z :=
    Cell.balanced_cost (o (0,t)) (low _) (low _) (low _)
  choose y q f using one
  have inner (s : Side A.Tile) : A.plan.Central W s (y s.2) := by
    rcases s with ⟨i,t⟩
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact f t
    · exact Cell.Balanced.rotate (f t)
    exact Cell.Balanced.rotate (Cell.Balanced.rotate (f t))
  let r := Fintype.equivFin A.Tile
  let x (t) := ((y t).1+offsetX m (r t),(y t).2)
  have h (i) : SmallRat2 (512*(n+1)+Fintype.card A.Tile) (x i) :=
    ⟨((q i).1.add (offsetX_cost (n := m) (r i))).mono (by unfold m;omega),
      (q i).2.mono (by unfold m;omega)⟩
  have b : n ≤ m := by unfold m;omega
  refine ⟨x,⟨fun i => ⟨(h i).1.toRat,(h i).2.toRat⟩,?_,?_,?_⟩,h⟩
  · exact fun i j e => r.injective (offsetX_inj (q i).1 (q j).1 (r i) (r j) e)
  · exact fun t v => offsetX_avoid (q t).1 ((low v).1.mono b) (r t)
  intro s
  have v := offsetX_pos m (r s.2)
  change Cell.Balanced (W (A.plan.base s)) (W (A.plan.base (Cap.turn s)))
    (W (A.plan.base (prev s))) ((y s.2).1 + offsetX m (r s.2),(y s.2).2)
  exact Cell.Balanced.shifted (t := offsetX m (r s.2)) (inner s)
    ((low (A.plan.base s)).mono b) ((low (A.plan.base (Cap.turn s))).mono b)
    ((low (A.plan.base (prev s))).mono b) (q s.2) (le_of_lt v.1) v.2

end VertexDecision.Cap.Pins.Parameters
