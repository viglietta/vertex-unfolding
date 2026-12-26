import VertexDecision.RoofClock

namespace VertexDecision.Scan
open Cap Cap.Pins Cap.Patch
set_option synthInstance.maxSize 16384

def routeFee (d : ℕ) := d*3 + d*(2*d+2)
def routeBudget (r : ℕ) := (6*r)*3*(2*(6*r)*(6*r)) + routeFee (6*r)

theorem route_mono {r s : ℕ} (h : r ≤ s) : routeBudget r ≤ routeBudget s := by
  unfold routeBudget routeFee
  gcongr

variable {U K R : Type} [Fintype K] [Fintype R] [DecidableEq U] [DecidableEq R]
    (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))

def routeClock :
    ((Nonroot (leader A r k) → Fin 3) × Links A.Tile (Nonroot (leader A r k))) × ℕ :=
  let n := (tiles A (order k) (order_all k) r).length
  let s := run (leader A r k) (seams A r k) n
  let y := fun i : Nonroot (leader A r k) => read (leader A r k) 0 s.1 i.val
  ((fun i => (y i).2.2,⟨fun i => (y i).2.1, Subtype.val⟩),s.2+routeFee n)

theorem routeClock_ok :
    (routeClock A r k).1 = (marks A r k,routes A r k) ∧
      (routeClock A r k).2 ≤ routeBudget (Fintype.card R) := by
  let n := (tiles A (order k) (order_all k) r).length
  have s := run_spec (leader A r k) (seams A r k) n
  have q : n ≤ 6*Fintype.card R := tiles_size _ _ _ _
  have w : (seams A r k).length ≤ n*3 := table_size _ _
  constructor
  · dsimp only [routeClock]
    unfold n at s
    rw [s.1]
    rfl
  refine (Nat.add_le_add_right s.2 (routeFee n)).trans ?_
  unfold routeBudget routeFee
  gcongr
  exact w.trans (by gcongr)

end VertexDecision.Scan
