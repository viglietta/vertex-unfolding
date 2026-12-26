import VertexDecision.FiniteCorners
import VertexDecision.ChartClock

namespace VertexDecision.Trace.Build
open VertexDecision.Array Scan

variable {n m : ℕ}

def footprint := 36000*36000
def patchBudget := 40*footprint + footprint*footprint +
  (footprint*footprint)*(2*footprint*footprint)

def patchWork (L : ℕ) (v : Node) :=
  let p := (squares L v).data
  let root := base L designs v
  let es := neighbors p
  40*footprint + p.length*p.length + (Scan.run root es p.length).2

theorem patchWork_le (L : ℕ) (v : Node) : patchWork L v ≤ patchBudget := by
  let p := (squares L v).data
  let r := base L designs v
  have k : p.length ≤ footprint := squares_bound L v
  have e := Nat.mul_le_mul k k
  have j := (neighbors_size p).trans e
  have g := (run_spec r (neighbors p) p.length).2
  exact Nat.add_le_add (Nat.add_le_add_left e _) (g.trans (Nat.mul_le_mul j
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ k) k)))

def patches (L : ℕ) := ((bodies L).data.map fun x => patchWork L (node x)).sum

theorem patches_le (L : ℕ) : patches L ≤ 2*slotCount L * patchBudget := by
  have k (l : List (Spine.Body L)) :
      (l.map fun x => patchWork L (node x)).sum ≤ l.length * patchBudget := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*_)]
      exact Nat.add_le_add (patchWork_le _ _) ih
  exact (k _).trans (Nat.mul_le_mul_right _ (bodies_bound L))

noncomputable def gridWork (Q : Fin m → Equation (Fin n)) :=
  let L := n+3*m
  let x := (flagList Q).data.length + (armList Q).data.length
  patches L + (addresses L).data.length*((schedule Q).length+2) +
    4*(pieces Q).data.length*(footprint+(taps Q).data.length) + x*(x+1)

def gridBudget (b : ℕ) := 2*b*patchBudget + 96*b*(7*b+2) +
  4*b*(footprint+96*b) + (162*b+10*b)*((162*b+10*b)+1)

theorem gridWork_le (Q : Fin m → Equation (Fin n)) {b : ℕ}
    (z : panelBudget (n+3*m) ≤ b) : gridWork Q ≤ gridBudget b := by
  let L := n+3*m
  have low : slotCount L ≤ b := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2592004992)).trans z
  have one : m ≤ b := le_trans (by unfold slotCount L; nlinarith [Nat.zero_le n,Nat.zero_le m]) low
  have slots : (addresses L).data.length ≤ 96*b := by
    apply le_trans _ (Nat.mul_le_mul_left 96 low)
    simp only [addresses,Listing.prod_length,Listing.fin_length,Listing.bool_length,slotCount]
    exact le_of_eq (by ring)
  have a := (patches_le L).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 low))
  have c := (task_count Q).trans (Nat.mul_le_mul_left _ one)
  have t := (taps_bound Q).trans (Nat.mul_le_mul_left _ low)
  have p := (pieces_bound Q).trans z
  have v := (flags_bound Q).trans (Nat.mul_le_mul_left _ z)
  have f := (arms_bound Q).trans (Nat.mul_le_mul_left _ z)
  unfold gridWork gridBudget
  dsimp only
  gcongr

end VertexDecision.Trace.Build
