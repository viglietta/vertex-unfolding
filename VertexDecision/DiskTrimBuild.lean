import VertexDecision.DiskTrimInteger
import VertexDecision.DiskTrimDegree
import VertexDecision.DiskTrimGlobalSchedule

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore)

local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Pt" => TrimV (Low (R:=R)) A.WallIndex A.Bottom c.sel
local notation "Face" => TrimF U A.WallIndex c.sel


local notation "Uses" => A.strip.trimUses A.sideLabel c.sel c.order
local notation "Edge" => A.strip.trimEdge A.sideLabel c.sel c.order

variable {c} {b : Batch (UnitDisk A.WallIndex c.sel)}
    {g : UnitDisk A.WallIndex c.sel → Fin 3} {W : UnitDisk A.WallIndex c.sel → V3}

local notation "Body" => trimmed c.sel c.p b g W
local notation "FlagsAt" => Uses b.sort A.stripBase A.tile_count g
local notation "Adj" => Edge b.sort A.stripBase A.tile_count g

variable (c)

def TrimSeats (b : Batch Disk) (g : Disk → Fin 3) : Prop :=
  ∃ f : ∀ d, A.strip.Requests A.sideLabel Parameters.tipIndex c.sel c.order c.which d → Trim.Index,
    ∀ d, Function.Injective (f d) ∧ ∀ e,
      let k := (A.strip.visit A.sideLabel Parameters.tipIndex c.sel c.order c.which e.val).1
      b.sort d (Trim.orig (g d) (f d e)) = k ∧
      b.sort d (Trim.orig (g d) (Trim.next (f d e))) = k

theorem integer27 (n : ℕ) (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n) :
    ∃ (b : Batch Disk) (g : Disk → Fin 3) (W : Disk → V3) (x : Pt → ETR.Point) (a : ℕ),
      let p := trimmed c.sel c.p b g W
      let y := ETR.spatial ∘ x
      let u := Uses b.sort A.stripBase A.tile_count g
      let j := Edge b.sort A.stripBase A.tile_count g
      c.Scheduled c.allowance b ∧ (∀ d, c.t ≤ b.t d) ∧ c.TrimSeats b g ∧
      Trim.Global c.M c.q Wall (rimPos c.sel c.p) c.rank b g W ∧
      0 < a ∧ y = Dilation.mul (a:ℝ) p ∧ PolyhedralSphere (FaceOn y u) y u j ∧
      (∀ f, Flags.mass (u f) ≤ max n 8) ∧ (∀ v, Flags.mass (j v) ≤ 27) := by
  obtain ⟨b,sched,defined,exact,large⟩ := c.rational_schedule
  obtain ⟨g,f,alloc,sides,_,degree⟩ :=
    A.trim_design A.sideLabel c.sel c.order b.sort Parameters.tipIndex c.which n plates
  obtain ⟨W,h⟩ := sched.trim_global g
  obtain ⟨x,a,pos,eq,sphere⟩ := trim_cleared h defined exact
  exact ⟨b,g,W,x,a,sched,large,⟨f,alloc⟩,h,pos,eq,sphere,sides,degree _ _ _ sphere⟩

end
end VertexDecision.Cap.Pins.StripCore
