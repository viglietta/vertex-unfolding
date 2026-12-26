import VertexDecision.InputKey
import VertexDecision.MovingGrid

namespace VertexDecision.Cap.Patch.Select.InputKey

open Flare Plates Pins Pins.Parameters VertexDecision.Dyadic
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R]
  {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
  {j : A.Tile} {sel : Nonroot j → Fin 3} [DecidableEq A.Tile] [DecidableEq A.WallIndex]
  {k : InputKey (Belt R) A.Tile A.WallIndex}
  (a : k.Fits A.plan A.plates.special)

include a

omit [DecidableEq A.Tile] in
theorem Fits.shaft (b : Bool) (p : A.WallIndex) :
    k.shaft b p = Parameters.shaft A b p := by
  cases b <;> simp [InputKey.shaft,a.key,Parameters.shaft,A.plan_start,A.plan_end,a.base]

variable {g : Layout R (4*Fintype.card R)}
  (f : g.Valid A (X 0) (pos 0)) (n : ℕ) (H ε : ℚ)

include f

set_option synthInstance.maxSize 16384 in
theorem Fits.ready
    (tiles : A.Tile ≃ Fin (Fintype.card A.Tile))
    (steps : List (Ordinary A.WallIndex sel))
    (full : ∀ i, i ∈ steps)
    (size : steps.length = Nat.card (Ordinary A.WallIndex sel)) :
    (g.program A n H ε).Matches X pos
      (k.recipe sel (g.low n H) tiles (Scan.order tiles)
        ((List.finRange _).map g.index.symm) steps) := by
  refine ⟨fun v => f.low n H v,tiles.injective,a.base,a.shaft,fun i => a.roof i.val,
    Scan.order_all tiles,?_,full,Scan.order_size tiles,?_,?_⟩
  · intro i
    exact List.mem_map.mpr ⟨g.index i,List.mem_finRange _,g.index.symm_apply_apply i⟩
  · change ((List.finRange _).map g.index.symm).length = _
    simp [Belt,Fintype.card_prod,mul_comm]
  · change steps.length = _
    simp only [← Nat.card_eq_fintype_card]
    exact size

end VertexDecision.Cap.Patch.Select.InputKey
