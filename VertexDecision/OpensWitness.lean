import VertexDecision.Noncrossing
import VertexDecision.LinkIsolated

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Outline DiskSection LinkGuard DiskSection.Stitches
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 300000
set_option Elab.async false

variable {V T U K R : Type} {r : T}
variable [Fintype R] [Fintype T] [Fintype V] [Fintype U]
variable (A : Pins U K R)
variable (L : Outline V T A.plates.Label)
variable (agree : ∀ w, L.succ w = A.plates.walk w)
variable (sel : Nonroot r → Fin 3)
variable (order : Ordinary A.plates.Label sel → Bool)
variable (count : Fintype.card T + 2 = Fintype.card (Option A.plates.Label))
variable (pos : CoreV V A.plates.Label A.Bottom sel → V3)
variable (ends : Bool → A.plates.Label → Fin 3)
variable (which : Ordinary A.plates.Label sel → Row → Bool → Bool)
variable (G : Links T (Nonroot r))
variable (M q t δ : ℝ) (rank : UnitDisk A.plates.Label sel → ℝ)

local notation "sp" => A.plates.special
local notation "C" => A.plates.bands L agree
local notation "core" => L.coreFace sp sel order C count pos
local notation "cut" => splitEdge sp sel
local notation "pinAt" => L.pin sp sel order pos ends which
local notation "data" => L.Parameters sp sel order C count pos ends which G M q t δ rationals rank
local notation "Use" => L.shellUses sp sel order
local notation "Adj" => L.shellEdge sp sel order

local notation "DiskId" => UnitDisk A.plates.Label sel
local notation "EdgeId" => SurfaceE A.plates.Label sel
local notation "VertexId" => SurfaceV V A.plates.Label A.Bottom sel
local notation "CoreId" => CoreV V A.plates.Label A.Bottom sel
local notation "WallId" => CoreF U A.plates.Label sel
local notation "TileId" => IndexF U A.plates.Label sel
open Rim
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 500000

local notation "here" => rimPos sel pos
local notation "Graph" => L.structureGraph sp G sel order

theorem opens_witness (p : data)
    {b : Batch DiskId} {pts : VertexId → V3} {uses : TileId → VertexId → Prop}
    (w : A.Witness L agree sel order count pos ends which G M q t rank b pts uses) :
    A.Original sel pos ↔ Opens pts uses (Adj b.sort C count) := by
  refine ⟨fun task => ?_,fun h => w.reverse _ h⟩
  apply (w.transfer (Hinges uses (Adj b.sort C count))).mp
  rw [w.incidence]
  obtain ⟨ρ,cutRanks,tour⟩ := L.rim_readings sp sel order C count b w.sphere
  obtain ⟨u,d,v,eq,non,conn,kept⟩ := w.forward task ρ cutRanks
  have support : u.supports core here cut M := by
    unfold Seats.supports
    rw [eq]
    exact p.supports
  have first : core Shell.firstWall (u.point here (cut,false)) := by
    rw [eq]
    exact L.first_entry sp sel order C count pos ends which (p.ends false)
  have last : core (Shell.filler cut) (u.point here (cut,true)) := by
    rw [eq]
    exact L.last_entry sp sel order C count pos ends which (p.ends true)
  have z : Sound b u here d v M q rank :=
    ⟨w.valid,fun _ _ _ _ h => Seats.pair_on w.valid support first last h,kept⟩
  have iso := A.isolated_witness L agree sel order count pos ends which G M q t δ rank
    p w v kept.connected
  have safe := rim_safe w.sphere w.valid u support first last ρ tour non
  have world := w.sphere
  rw [install_faces w.valid] at world
  refine z.opens world (exact_tree _ _ _ _ p.spans).1 conn iso ?_
  intro j k i e
  have atp : i = original sel (socket sel j k) :=
    world.distinct (e.symm.trans (install_old sel pos b (socket sel j k)).symm)
  rw [atp]
  exact safe j k

end VertexDecision.Cap.Pins
