import VertexDecision.UniversalWideTimeStrip

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

namespace VertexDecision
def Instance.smallPlates (P : Instance) (n : ℕ) :=
  P.valid ∧ (∀ f, Flags.mass (P.uses f) ≤ max n 8) ∧
    (∀ v, Flags.mass (P.adj v) ≤ 25) ∧ (∃ v, Flags.mass (P.adj v) = 25)
end VertexDecision
noncomputable section
namespace VertexDecision.Universal.WideTime
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)
open Decor (Weld Sound)
open Decor.Time (BaseData Job Request)
open Printer
open VertexDecision.Universal.Lattice.Time.SourceTable (scale pos scaleT)
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false



open DiskSection Cap Cap.Outline Cap.Pins FrameRecover Variants
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option maxHeartbeats 1100000
variable {U K R : Type} {A : Cap.Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {c : A.StripCore}

private theorem count_cast {X : Type} {a b : Fintype X} {p : X → Prop} :
    @Flags.mass X a p = @Flags.mass X b p := by rw [Subsingleton.elim a b]

local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "CorePts" => CoreV (Low (R:=R)) A.WallIndex A.Bottom c.sel
local notation "OldF" => CoreF U A.WallIndex c.sel
local notation "SetOf" => Expansion CorePts OldF Disk
local notation "Pt" => ShortV (Low (R:=R)) A.WallIndex A.Bottom c.sel
local notation "Face" => ShortF U A.WallIndex c.sel

variable {b : Batch (UnitDisk A.WallIndex c.sel)}
    {g : UnitDisk A.WallIndex c.sel → Fin 3} {W : UnitDisk A.WallIndex c.sel → Flare.V3}

local notation "Body" => shortened c.sel c.p b g W
local notation "Old" => A.strip.coreUses A.sideLabel c.sel c.order A.stripBase A.tile_count
local notation "FlagsAt" => A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g
local notation "Adj" => A.strip.shortEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g

variable (c)

theorem shortRecords (n : ℕ) (small : ∀ i, Flags.mass (A.plates.uses i) ≤ n)
    (privateStart : ∀ i, A.pin i ≠ A.plates.start)
    {C : R → Flare.V2} (fit : A.congruent C (outlineFloor c.p)) :
    ∃ (e : SetOf) (P : Instance) (i : U ↪ P.F), Full e ∧ (extension e).Represents P ∧
      P.smallPlates n ∧ Fintype.card P.F + Fintype.card P.N + 5253 = 15057 * Fintype.card R ∧
      (P.selection i ↔ A.Paper C) ∧ P.preserves i := by
  obtain ⟨b,sched,defined,exact,tall⟩ := c.short_rational_schedule
  let g := A.strip.scheme c.sel b.sort
  obtain ⟨W,h⟩ := sched.short_global g
  obtain ⟨e,valid,z,rows⟩ := stripExpansion h defined exact
  obtain ⟨pos,scaled⟩ := cleared valid
  rw [z] at scaled
  let u := A.strip.shortUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g
  let j := A.strip.shortEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g
  let y := ETR.spatial ∘ integer e
  have sphere : PolyhedralSphere (FaceOn y u) y u j := by
    unfold y
    rw [scaled]
    exact Dilation.sphere pos (StripCore.short_realized h)
  let P : Instance := ⟨_,_,inferInstance,inferInstance,integer e,u,j⟩
  let i : U ↪ P.F := ⟨c.shortOriginalFace,c.short_original_inj⟩
  have ans : P.selection i ↔ A.Paper C :=
    (StripCore.short_base_iff (g:=g) pos scaled sphere.distinct fit).symm
  have degree := A.exactly_twenty_five A.sideLabel c.sel c.order b.sort c.ready.hits
  refine ⟨e,P,i,valid,written valid rows sphere,⟨sphere,?_,?_,?_⟩,A.short_total c.sel,ans,?_⟩
  · intro f
    exact count_cast.trans_le (A.strip.short_size A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g n small f)
  · intro v
    rw [neighbors sphere]
    exact count_cast.trans_le (degree.1 v)
  · obtain ⟨v,hv⟩ := degree.2
    refine ⟨v,?_⟩
    rw [neighbors sphere]
    exact count_cast.trans hv
  exact StripCore.short_preserved h tall privateStart pos scaled

end
end VertexDecision.Universal.WideTime
