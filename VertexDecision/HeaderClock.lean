import VertexDecision.PatchMeter
import VertexDecision.CompileClock

namespace VertexDecision.Scan
open Cap Cap.Pins Cap.Patch Cap.Patch.Select

variable {R T P : Type} [Fintype R] (b : Bundle R) (f : Dyadic.Layout R (4*Fintype.card R))

def Bundle.origin (i : Plates.Belt R) := Meter.out (f.lowClock b.head.H b.offset b.target i)

def Bundle.row (u : Plates.Belt R) :=
  let i := if u.2 = 0 then u.1 else f.along u.1
  Meter.wall (b.origin f u) (b.origin f (f.advance u)) (f.xy i)
    b.head.H (f.z i) (b.rate u)

def Bundle.prepare (h ν δ r : ℚ) (base : Side T → Plates.Belt R)
    (key : Bool → P → Side T) : Header (Plates.Belt R) T P :=
  ⟨b.origin f,fun a p => (b.row f (base (key a p))).1,key,b.head.H,h,ν,δ,r⟩

def Bundle.fee :=
  ∑ i : Fin (4*Fintype.card R), let u := f.index.symm i
    Meter.fee (f.lowClock b.head.H b.offset b.target u)+(b.row f u).2+12

theorem Bundle.fee_bound : b.fee f ≤ 4*Fintype.card R*164 := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (f:=fun i : Fin (4*Fintype.card R) =>
    let u := f.index.symm i
    Meter.fee (f.lowClock b.head.H b.offset b.target u)+(b.row f u).2+12)
    (g:=fun _ => 164) ?_).trans (by simp)
  intro i _
  let u := f.index.symm i
  have a : Meter.fee (f.lowClock b.head.H b.offset b.target u) ≤ 52 := by
    unfold Dyadic.Layout.lowClock
    dsimp only
    split <;> exact Nat.le_of_ble_eq_true rfl
  let j := if u.2 = 0 then u.1 else f.along u.1
  have c : (b.row f u).2 ≤ 100 := (Meter.wall_ok (b.origin f u) (b.origin f (f.advance u))
    (f.xy j) b.head.H (f.z j) (b.rate u)).2
  exact (Nat.add_le_add_right (Nat.add_le_add a c) 12).trans (by decide)

variable {U K : Type} [Fintype U] [Fintype K]
    [DecidableEq U] [DecidableEq K] [DecidableEq R]
    (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (C M : R → Tilt.P2) (F : U → Tilt.P2) (n s : ℕ)

local notation "S" => compile A r k C M F n s
local notation "g" => grid A (order k) M F (numbering r)
local notation "N" => 1500*(baseBits n s+Fintype.card R+Fintype.card U+1)

theorem origin_eq :
    (S).origin f = (g).shifted f N (S).head.H := by
  funext i
  unfold Bundle.origin Dyadic.Layout.lowClock Dyadic.Layout.shifted
  dsimp only
  split <;> rfl

theorem row_eq (u) : ((S).row f u).1 = (g).wall f N (S).head.H (S).head.ε u := by
  rw [Bundle.row,(Meter.wall_ok _ _ _ _ _ _).1,origin_eq]
  rfl

theorem prepare_eq (h ν δ v : ℚ) (base : Side T → Plates.Belt R)
    (key : Bool → P → Side T) :
    (S).prepare f h ν δ v base key =
      (g).header f N (S).head.H (S).head.ε h ν δ v base key := by
  simp only [Bundle.prepare,origin_eq,row_eq,Dyadic.Layout.header]

end VertexDecision.Scan
