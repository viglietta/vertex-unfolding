import VertexDecision.UniversalWideTimeExpansionTable

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexDecision.Scan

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

theorem stripExpansion
    (h : ShortBand.Global c.M c.q Wall (rimPos c.sel c.p) c.rank b g W)
    (defined : ∀ d, (b.chart d).Defined rationals) (exact : ∀ d, b.t d ∈ rationals) :
    ∃ e : SetOf, Full e ∧ Alg.embed ∘ coord e = Body ∧
      ∀ i j, j ∈ cornerList e i ↔ FlagsAt i j := by
  choose p hp using fun i => rational _ (c.ready.positions i)
  choose a ga ha using fun d => chartPatch (W:=W d) (defined d) (exact d)
    (StripCore.short_rational h defined exact (.inr (d,none))) (g d)
  let rows := fun f : OldF => (allOf CorePts).filter fun i => decide (Old f i)
  let place := fun d i => socket (V:=Low (R:=R)) (B:=A.Bottom) c.sel d (b.sort d i)
  let e : SetOf := ⟨allOf CorePts,allOf OldF,allOf Disk,p,rows,a,place⟩
  have eq : Alg.embed ∘ coord e = Body := by
    funext i
    rcases i with i|⟨d,i⟩
    · exact hp i
    exact ha d (.inr i)
  have injective : Function.Injective (coord e) := by
    have u := (StripCore.short_realized h).distinct
    rw [← eq] at u
    exact Function.Injective.of_comp u
  refine ⟨e,⟨allOf_mem,allOf_mem,allOf_mem,allOf_unique _,allOf_unique _,allOf_unique _,
    fun i => (allOf_unique _).filter _,?_,?_,injective⟩,eq,?_⟩
  · intro d i j t
    exact (b.sort d).injective (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj t))).1
  · intro d i
    apply Alg.embed_injective
    exact (hp (place d i)).trans ((h.valid.at_base d i).symm.trans (ha d (.inl i)).symm)
  rintro (f|⟨d,f⟩) j
  · rcases j with j|j
    · change _ ↔ Old f j
      simp [cornerList,e,rows,allOf_mem]
    change _ ↔ False
    simp [cornerList]
  rw [cornerList,List.mem_map]
  change (∃ i, i ∈ ShortBand.cycle (a d).choice f ∧ put e d i = j) ↔ _
  have putEq : put e d = shortPoint c.sel b.sort d := by
    funext i
    cases i <;> rfl
  simp only [putEq,ga,ShortBand.cycle_has]
  rfl

end

end VertexDecision.Universal.WideTime
