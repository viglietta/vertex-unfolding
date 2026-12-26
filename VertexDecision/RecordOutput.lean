import VertexDecision.RecordProbe
import VertexDecision.AngleSelect

namespace VertexDecision.Scan
open Flare Cap Cap.Pins Cap.Outline Cap.Plates Cap.Patch DiskSection
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option Elab.async false

section
open scoped Classical
noncomputable abbrev ordDisks {U K R : Type} [Fintype R] (A : Pins U K R) {j : A.Tile}
    (sel : Nonroot j → Fin 3) : Fintype (UnitDisk A.WallIndex sel) := inferInstance
end

theorem slots_at {X J : Type} [Fintype X] [DecidableEq X] {net : Alg.Network X J}
    (h : net.Complete) : (((net.nodes.length:ℚ)+1:ℚ):ℝ) = slots X := by
  rw [h.size]
  simp only [slots,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]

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

def ranked :=
  let l := unitList pool sel
  Angle.listed l.unique l.all_unique M (fun d i => Y (.inl (.inr (i,d))))

def terminal := records A es all r sel ord G Y M t n (ranked A es all r sel Y M)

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

theorem terminal_ok
    (count : Nat.card D + 1 ≤ n)
    (size : ∀ u, Flags.mass (A.plates.uses u) ≤ 18)
    (ready : A.ReadyRun task n sel G ord point M t) :
    (a0).Result vs task (coordinateBudget n (Fintype.card R)) := by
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
  obtain ⟨geo,equiv,sides,bound,uniq,_⟩ := A.from_table A.plan A.ordered sel ord A.tile_count
    point Parameters.tipIndex which G M q0 t L (fun i => (z i:ℝ)) (a0)
    A.complete q start 18 size cost rows full (network_graph pool sel ord (fits A es all r) G)
    rfl rfl (fun _ => rfl) (fun _ => rfl) rfl typ
    rfl vs verts
  have poly : PolyhedralSphere (FaceOn (ETR.spatial ∘ x0) u0) (ETR.spatial ∘ x0) u0 adj :=
    sphereFintype geo
  have arity := aligned_size (p := u0) sides
  have h := fit_coordinate_budget (A.final_counts sel).1 (A.final_counts sel).2 bound
  refine ⟨(a0).names_all verts full,(a0).tiles_all rows.all full,uniq,h,
    adj,poly,arity _,?_,yes.symm.trans equiv⟩
  intro v
  rw [neighbors poly v]
  have eq : (u0) = A.plan.shellUses A.plates.special sel ord
      (a0).printer.order A.foundation A.tile_count :=
    funext fun i => funext fun y => propext
      (A.plan.recorded_row A.plates.special sel ord A.foundation A.tile_count (a0) rfl rows i y)
  rw [show (fun i => (u0) i v) = (fun i => A.plan.shellUses A.plates.special sel ord
      (a0).printer.order A.foundation A.tile_count i v) from congrArg (fun f => fun i => f i v) eq]
  exact Few.mass.mp (A.incident_bound sel ord (a0).printer.order size v)

end VertexDecision.Scan
