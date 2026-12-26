import VertexDecision.RecordBudget

namespace VertexDecision.Scan
open Flare Cap Cap.Pins Cap.Outline Cap.Plates Cap.Patch DiskSection
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option Elab.async false

def rankClock {X : Type} [DecidableEq X] (l : Listing X) (M : ℚ) (x : X → Fin 3 → Tilt.P3) :=
  let _ : Fintype X := Fintype.ofList l.unique l.all_unique
  Angle.timed M x

theorem rankClock_eq {X : Type} [DecidableEq X] (l : Listing X) (M : ℚ)
    (x : X → Fin 3 → Tilt.P3) :
    (rankClock l M x).1 = Angle.listed l.unique l.all_unique M x ∧
    (rankClock l M x).2 ≤ Angle.budget (Nat.card X) := by
  let _ : Fintype X := Fintype.ofList l.unique l.all_unique
  rw [Nat.card_eq_fintype_card]
  exact ⟨Angle.timed_eq _ _,Angle.timed_bound _ _⟩

theorem angle_mono {d e : ℕ} (h : d ≤ e) : Angle.budget d ≤ Angle.budget e := by
  dsimp only [Angle.budget,Angle.eventLimit]
  gcongr

theorem disk_edges_le {T P : Type} [Fintype T] [Fintype P] {j : T}
    (sel : Nonroot j → Fin 3) : Nat.card (SurfaceE P sel) ≤ Nat.card (UnitDisk P sel) := by
  classical
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Nat.le_of_lt (Nat.lt_of_succ_le (card_edge (r := j) (P := P)
    (C := Ordinary P sel)).le)

def terminalBudget (r u n : ℕ) := Angle.budget (212*r) + Alg.Data.diskBound r u n

theorem terminalBudget_mono {r u n r' u' n' : ℕ} (a : r ≤ r') (b : u ≤ u') (c : n ≤ n') :
    terminalBudget r u n ≤ terminalBudget r' u' n' := by
  apply Nat.add_le_add (angle_mono (Nat.mul_le_mul_left _ a))
  unfold Alg.Data.diskBound
  exact Alg.Data.bound_mono (by gcongr) (by gcongr) (by gcongr) (by gcongr) (by gcongr) c

variable {U K R : Type} [DecidableEq R] [DecidableEq U] [Fintype R]
    (A : Pins U K R) (es : List K) (all : ∀ i, i ∈ es)
    (r : R ≃ Fin (Fintype.card R)) {j : A.Tile} (sel : Nonroot j → Fin 3)
    (ord : Ordinary A.WallIndex sel → Bool) (G : Links A.Tile (Nonroot j))
    (Y : CoreV (Belt R) A.WallIndex A.Bottom sel → Alg.P) (M t : ℚ) (n : ℕ)

attribute [local instance] diskDE edgeDE
local notation "D" => UnitDisk A.WallIndex sel
local notation "V" => CoreV (Belt R) A.WallIndex A.Bottom sel
local notation "pool" => roofSet A es all r
local notation "key" => outline A es all r
local notation "vs" => Listing.data (coreVertices A es all r sel)


def timedTerminal :=
  let l := unitList pool sel
  let p := rankClock l M (fun d i => Y (.inl (.inr (i,d))))
  let a := records A es all r sel ord G Y M t n p.1
  (a,p.2+a.work (a.names vs).length)

open scoped Classical
attribute [local instance 2000] ordWalls ordDisks
variable [Fintype U] [Fintype K]
local notation "a0" => terminal A es all r sel ord G Y M t n

theorem timedTerminal_ok :
    let out := timedTerminal A es all r sel ord G Y M t n
    out.1 = a0 ∧ out.2 ≤ terminalBudget (Fintype.card R) (Fintype.card U) n := by
  have eq := rankClock_eq (unitList pool sel) M (fun d i => Y (.inl (.inr (i,d))))
  dsimp only [timedTerminal]
  rw [eq.1]
  refine ⟨rfl,Nat.add_le_add (eq.2.trans (angle_mono (A.final_counts sel).2)) ?_⟩
  have rows := records_listed A es all r sel ord G Y M t n (ranked A es all r sel Y M)
  have full := network_complete pool key sel ord G
  have faces : Nat.card (A.FinalFaces sel) ≤ Fintype.card U + 12084*Fintype.card R := by
    rw [selection_total]
    have x := (A.final_counts sel).2
    omega
  exact (a0).disk_work vs rows full (List.nodup_dedup _) (List.nodup_dedup _)
    (A.final_counts sel).2 (disk_edges_le sel) faces (A.final_counts sel).1

end VertexDecision.Scan
