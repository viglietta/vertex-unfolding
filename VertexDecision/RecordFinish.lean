import VertexDecision.LabelClock
import VertexDecision.SerializeClock
import VertexDecision.RecordPeak

namespace VertexDecision.Scan
open Flare Cap Cap.Pins Cap.Outline Cap.Plates Cap.Patch DiskSection
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option Elab.async false


def finishBudget (r u e n : ℕ) :=
  prepareBudget r e + terminalBudget r u n + Alg.Data.writeBudget r u

theorem finishBudget_mono {r u e n r' u' e' n' : ℕ} (a : r ≤ r') (b : u ≤ u') (c : e ≤ e')
    (d : n ≤ n') : finishBudget r u e n ≤ finishBudget r' u' e' n' :=
  Nat.add_le_add (Nat.add_le_add (prepare_mono a c) (terminalBudget_mono a b d))
    (Alg.Data.writeBudget_mono a b)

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


def timedTable : Table × ℕ :=
  let out := timedTerminal A es all r sel ord G Y M t n
  (out.1.serialize vs,prepareClock A es all r sel ord + out.2 + out.1.serializeCharge vs)

open scoped Classical
attribute [local instance 2000] ordWalls ordDisks
variable [Fintype U] [Fintype K]
local notation "a0" => terminal A es all r sel ord G Y M t n


theorem timedTable_ok :
    let out := timedTable A es all r sel ord G Y M t n
    out.1 = (a0).serialize vs ∧
    out.2 ≤ finishBudget (Fintype.card R) (Fintype.card U) es.length n := by
  have h := timedTerminal_ok A es all r sel ord G Y M t n
  dsimp only [timedTable]
  rw [h.1]
  refine ⟨rfl,Nat.add_le_add (Nat.add_le_add (prepare_bound _ _ _ _ _ _) h.2) ?_⟩
  have rows := records_listed A es all r sel ord G Y M t n (ranked A es all r sel Y M)
  have full := network_complete pool key sel ord G
  have faces : Nat.card (A.FinalFaces sel) ≤ Fintype.card U + 12084*Fintype.card R := by
    rw [selection_total]
    have x := (A.final_counts sel).2
    omega
  exact (a0).serialize_bound vs rows full (List.nodup_dedup _)
    (A.final_counts sel).2 faces (A.final_counts sel).1 (vertices_size A es all r sel)

theorem timedTable_spec {task : Prop}
    (count : Nat.card D + 1 ≤ n)
    (size : ∀ u, Flags.mass (A.plates.uses u) ≤ 18)
    (ready : A.ReadyRun task n sel G ord (GridSweep.xyz ∘ Y) M t) :
    let out := timedTable A es all r sel ord G Y M t n
    out.1.Describes task (coordinateBudget n (Fintype.card R)) ∧
    out.2 ≤ finishBudget (Fintype.card R) (Fintype.card U) es.length n := by
  have h := timedTable_ok A es all r sel ord G Y M t n
  exact ⟨h.1.symm ▸ (terminal_ok A es all r sel ord G Y M t n count size ready).describe,h.2⟩

end VertexDecision.Scan
