import VertexDecision.OpenTable
import VertexDecision.PrintedOpens
import VertexDecision.Fabricate

noncomputable section
namespace VertexDecision.Scan
open Flare Cap Cap.Pins Cap.Outline Cap.Plates Cap.Patch DiskSection
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 580000
set_option Elab.async false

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

open scoped Classical
attribute [local instance 2000] ordWalls ordDisks

variable [Fintype U] [Fintype K] {task : Prop}
local notation "point" => GridSweep.xyz ∘ Y
local notation "a0" => terminal A es all r sel ord G Y M t n
local notation "u0" => fun i j => j ∈ Alg.Data.outputRow a0 i
local notation "q0" => slots D
local notation "x0" => Alg.Data.outputPoint a0 (Alg.Data.names a0 vs)
local notation "adj" => A.plan.shellEdge A.plates.special sel ord
    (Alg.Printer.order (Alg.Data.printer a0)) A.foundation A.tile_count




theorem BuiltWitness.opentable {book : Records (Belt R) A.WallIndex A.Bottom U sel}
    {names : List (CoreV (Belt R) A.WallIndex A.Bottom sel)} {bits : ℕ}
    (ok : BuiltWitness A sel ord G Y M t task book names)
    (e : book.Result names task bits) :
    task ↔ (book.serialize names).hasNoncrossing := by
  have yes := BuiltWitness.opens A sel ord G Y M t ok
  obtain ⟨which,L,rank,b,p,source,sort,w⟩ := ok
  have old := w.sphere
  rw [← w.incidence] at old
  rw [← sort] at yes
  exact e.open_from (sphereFintype old) yes.mp

end VertexDecision.Scan

namespace VertexDecision.Scan
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 580000
set_option Elab.async false

open Flare Cap Cap.Pins Cap.Patch Cap.Outline

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    [DecidableEq U] [DecidableEq K] [DecidableEq R]
    {A : Pins U K R} (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    {C M : R → Tilt.P2} {F : U → Tilt.P2} {n b : ℕ}

attribute [local instance] diskDE edgeDE
open scoped Classical
attribute [local instance 2000] ordWalls ordDisks
variable {task : Prop} {w : U → ℝ}

theorem fabricate_opens (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    task ↔ (fabricate A r k C M F n b).hasNoncrossing := by
  exact BuiltWitness.opentable _ _ _ _ _ _ _ (printed_witness r k data capacity)
    (printed_ok r k data capacity)

end VertexDecision.Scan
