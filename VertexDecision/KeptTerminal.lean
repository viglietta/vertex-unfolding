import VertexDecision.KeptInteger
import VertexDecision.Printed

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


def BuiltWitness (task : Prop) (book : Records (Belt R) A.WallIndex A.Bottom U sel)
    (names : List V) :=
  ∃ which L rank b,
    A.plan.Parameters A.plates.special sel ord A.foundation A.tile_count
      point Parameters.tipIndex which G M q0 t L rationals rank ∧
    (A.Original sel point ↔ task) ∧
    Batch.sort b = book.printer.order ∧
    A.Witness A.plan A.ordered sel ord A.tile_count point Parameters.tipIndex which G
      M q0 t rank b (ETR.spatial ∘ book.outputPoint (book.names names))
        (fun i j => j ∈ book.outputRow i)

theorem terminal_witness
    (count : Nat.card D + 1 ≤ n)
    (ready : A.ReadyRun task n sel G ord point M t) :
    BuiltWitness A sel ord G Y M t task a0 vs := by
  obtain ⟨which,L,rank,p,price,yes,start,sorted⟩ := ready
  let l := unitList pool sel
  let z := ranked A es all r sel Y M
  obtain ⟨space,bits,field⟩ := Angle.listed_correct l.unique l.all_unique M
    (fun d i => Y (.inl (.inr (i,d)))) p.space sorted (fun _ _ => rfl)
  have q : A.plan.Parameters A.plates.special sel ord A.foundation A.tile_count
      point Parameters.tipIndex which G M q0 t L rationals (fun i => (z i:ℝ)) :=
    ⟨p.core,space,p.clear,p.far,p.supports,p.ends,p.spans,p.hits,p.scale,p.many,field,
      p.height,p.positions⟩
  have cost : Prices n point M q0 t (fun i => (z i:ℝ)) :=
    ⟨price.positions,price.scale,price.many,price.height,fun i => (bits i).mono count⟩
  have rows := records_listed A es all r sel ord G Y M t n z
  have full := network_complete pool key sel ord G
  have verts := (coreVertices A es all r sel).all
  have typ : ((a0).q:ℝ) = slots D := slots_at full
  obtain ⟨b,sort,geo⟩ := A.records_witness A.plan A.ordered sel ord A.tile_count
    point Parameters.tipIndex which G M q0 t L (fun i => (z i:ℝ)) (a0)
    A.complete q start cost rows full (network_graph pool sel ord (fits A es all r) G)
    rfl rfl (fun _ => rfl) (fun _ => rfl) rfl typ
    rfl vs verts
  exact ⟨which,L,_,b,q,yes,sort,geo⟩

end VertexDecision.Scan
