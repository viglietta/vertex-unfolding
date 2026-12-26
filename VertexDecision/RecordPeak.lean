import VertexDecision.RecordClock

namespace VertexDecision.Scan
open Flare Cap Cap.Pins Cap.Outline Cap.Plates Cap.Patch DiskSection
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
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

theorem terminal_peak
    (count : Nat.card D + 1 ≤ n)
    (ready : A.ReadyRun task n sel G ord point M t) :
    (a0).printer.PeakBound ∧
      (a0).printer.limit ≤ armBits n + (212*Fintype.card R + 30)*(212*Fintype.card R) := by
  obtain ⟨which,L,rank,p,price,_,_,sorted⟩ := ready
  let l := unitList pool sel
  obtain ⟨_,bits,_⟩ := Angle.listed_correct l.unique l.all_unique M
    (fun d i => Y (.inl (.inr (i,d)))) p.space sorted (fun _ _ => rfl)
  have full := network_complete pool key sel ord G
  have typ : ((a0).q:ℝ) = slots D := slots_at full
  constructor
  · refine (a0).peak_bound full (fun i => price.positions i) price.scale ?_ price.height
      (fun d => (bits d).mono count)
    rw [typ]
    exact price.many
  · have b : (a0).net.nodes.length ≤ 212*Fintype.card R := by
      change (network pool key sel ord G).nodes.length ≤ _
      rw [full.size,← Nat.card_eq_fintype_card]
      exact (A.final_counts sel).2
    change armBits n + ((a0).net.nodes.length+30)*(a0).net.nodes.length ≤ _
    gcongr

end VertexDecision.Scan
