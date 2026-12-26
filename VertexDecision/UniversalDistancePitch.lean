import VertexDecision.UniversalWriteArray
import VertexDecision.UniversalKit

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8}

theorem near_iff : Slide.Near r (x-y) ↔ dist x y ≤ r := by
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  rfl

theorem pitch (ne : z ≠ w ∨ i ≠ j) : 800 ≤ dist (focus z i) (focus w j) := by
  let a := firstPort z i
  let b := firstPort w j
  by_contra! low
  change dist (center a.base) (center b.base) < 800 at low
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at low
  have d : near 400 a.base b.base := by
    simp only [center,abs_lt] at low
    have x : |(a.base.1:ℝ)-b.base.1| < 400 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have y : |(a.base.2:ℝ)-b.base.2| < 400 := abs_lt.mpr ⟨by linarith,by linarith⟩
    exact ⟨by exact_mod_cast x,by exact_mod_cast y⟩
  obtain ⟨f,g⟩ := Port.bands d
  exact ne.elim (fun l => l f) (fun l => l g)

theorem pitch_moved (D : Design Q s) (a : p.Used (n+3*m)) (b : q.Used (n+3*m))
    (ne : p.slot ≠ q.slot ∨ p.num ≠ q.num) :
    500 < dist (p.centerAt D.F D.W) (q.centerAt D.F D.W) := by
  by_contra! low
  have k := from_move (small_steps D.scale D.board) (Port.support a) (Port.support b)
    (Port.central a) (Port.central b) (by norm_num : (500:ℝ) ≤ 500)
    (by norm_num : ((500:ℝ)+5)/2 < ((400:ℤ):ℝ)) (near_iff.mpr low)
  obtain ⟨f,g⟩ := Port.bands k
  exact ne.elim (fun l => l f) (fun l => l g)

open VertexDecision.Universal.Lattice (Address)
def site (a : Address Q) := focus a.val.port.slot a.val.port.num

theorem distinct {a b : Address Q} (ne : a ≠ b) :
    a.val.port.slot ≠ b.val.port.slot ∨ a.val.port.num ≠ b.val.port.num := by
  by_contra! h
  apply ne
  apply Subtype.ext
  apply Tap.unique
  have l : a.val.port.left = b.val.port.left := a.property.trans b.property.symm
  have k := h.1
  have g := h.2
  generalize a.val.port = p, b.val.port = q at k g l ⊢
  cases p; cases q
  simp only at k g l
  congr

theorem address_pitch {a b : Address Q} (ne : a ≠ b) : 800 ≤ dist (site a) (site b) :=
  pitch (distinct ne)

theorem address_moved (D : Design Q s) {a b : Address Q} (ne : a ≠ b) :
    500 < dist (a.val.port.centerAt D.F D.W) (b.val.port.centerAt D.F D.W) :=
  pitch_moved D a.val.use b.val.use (distinct ne)

end VertexDecision.Universal.Distance
