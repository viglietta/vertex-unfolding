import VertexDecision.UniversalCompactBase
import VertexDecision.UniversalCompactSense

noncomputable section
namespace VertexDecision.Universal.Compact
open Flare
open VertexDecision.Array (Equation)
open Wire (Sheet)
open scoped Classical

set_option maxHeartbeats 450000
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q} {sense : Sheet u h Q → Bool}

theorem twelve (ok : TileTime.Compatible sense) (v : Distance.Block Q) (d : ℝ) :
    (rim d (Regular.mask sense v)).length ≤ 12 := by
  by_cases t : Regular.simple h v
  · have count := Regular.few sense t
    unfold Regular.Few at count
    unfold rim
    cases choice (Regular.mask sense v) with
    | some i => exact le_rfl
    | none =>
      change (Regular.rim d (Regular.mask sense v)).length ≤ 12
      rw [Regular.rim,List.length_map,Regular.stock,Regular.sides]
      omega
  obtain ⟨i,g⟩ := rotated ok t
  exact (length d i g).le

theorem thirteen (d : ℝ) (sense : Sheet u h Q → Bool) (v : Distance.Block Q) :
    (rim d (Regular.mask sense v)).length ≤ 13 := by
  unfold rim
  cases choice (Regular.mask sense v) with
  | some i => exact (show 12 ≤ 13 by decide)
  | none => exact Prong.thirteen d sense v

end VertexDecision.Universal.Compact
