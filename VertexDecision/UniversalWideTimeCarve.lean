import VertexDecision.UniversalWideTimeSeat
import VertexDecision.UniversalWideTimeCurtain

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.Param VertexDecision.Scan
noncomputable section
namespace VertexDecision.Universal.WideTime
open Cap Cap.Plates
open VertexMachine.Param.PinsTime (side tok)
open VertexMachine.Board (prod)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Cap Cap.Outline Cap.Pins Flare DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1100000
variable {U K R : Type} [Fintype R] [Fintype U] [Fintype K]
    {A : Pins U K R} {sel : Nonroot A.strip.root → Fin 3}

open Branches Cap.Links
variable {d : Slip A sel} {task : Prop} (h : Roster A d task)

local notation "Disk" => UnitDisk A.WallIndex sel
local notation "Graph" => A.strip.structureGraph A.sideLabel h.G sel h.order
local notation "Cut" => splitEdge A.sideLabel sel
local notation "Wall" => A.strip.coreFace A.sideLabel sel h.order A.stripBase A.tile_count h.core.p

local notation "CorePts" => CoreV (Low (R:=R)) A.WallIndex A.Bottom sel
local notation "OldF" => CoreF U A.WallIndex sel
local notation "SetOf" => Expansion CorePts OldF Disk
local notation "Pt" => ShortV (Low (R:=R)) A.WallIndex A.Bottom sel
local notation "Face" => ShortF U A.WallIndex sel

variable {b : Batch (UnitDisk A.WallIndex sel)} {g : UnitDisk A.WallIndex sel → Fin 3}
local notation "Body" => shortened sel h.core.p b g (roofTip d g)
local notation "Old" => A.strip.coreUses A.sideLabel sel h.order A.stripBase A.tile_count
local notation "FlagsAt" => A.strip.shortUses A.sideLabel sel h.order b.sort A.stripBase A.tile_count g
local notation "Adj" => A.strip.shortEdge A.sideLabel sel h.order b.sort A.stripBase A.tile_count g


def stage (d : Slip A sel) (g : Disk → Fin 3) (l : List CorePts) : SetOf :=
  ⟨l.dedup,d.faces.dedup,d.net.nodes,d.pos,d.row,bundleDoc d g,
   fun i j => d.rim i (d.printer.order i j)⟩

theorem Roster.carve {l : List CorePts} (all : ∀ i, i ∈ l)
    (sort : b.sort = d.printer.order)
    (v : ShortBand.Global h.core.M h.core.q Wall (rimPos sel h.core.p) h.core.rank b g (roofTip d g))
    (shots : ∀ i k, Alg.embed (patchPoint (bundleDoc d g i) k) =
      (ShortBand.profile b g i).pos (b.t i) (roofTip d g i) k) :
    let e := stage d g l
    Full e ∧ Alg.embed ∘ coord e = Body ∧ ∀ i j, j ∈ cornerList e i ↔ FlagsAt i j := by
  intro e
  have eq : Alg.embed ∘ coord e = Body := by
    funext i
    rcases i with i|⟨s,j⟩
    · rfl
    exact shots s (.inr j)
  have injective : Function.Injective (coord e) := by
    have u : Function.Injective (Body) := (StripCore.short_realized v).distinct
    rw [← eq] at u
    exact Function.Injective.of_comp u
  refine ⟨⟨fun i => List.mem_dedup.mpr (all i),fun j => List.mem_dedup.mpr (h.listed.all j),
    h.full.all,List.nodup_dedup _,List.nodup_dedup _,h.full.once,h.listed.once,?_,?_,injective⟩,eq,?_⟩
  · intro i k j t
    change d.rim i _ = d.rim i _ at t
    rw [h.rim] at t
    exact (d.printer.order i).injective (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj t))).1
  · intro i k
    apply Alg.embed_injective
    have endpt := (v.valid.at_base i k).symm.trans (shots i (.inl k)).symm
    change Alg.embed (d.pos (d.rim i (d.printer.order i k))) = _
    rw [h.rim,← sort]
    exact endpt
  rintro (f|⟨i,f⟩) j
  · rcases j with j|j
    · change _ ↔ Old f j
      simp [cornerList,e,stage,h.listed.exact]
    change _ ↔ False
    simp [cornerList]
  rw [cornerList,List.mem_map]
  change (∃ s, s ∈ ShortBand.cycle (g i) f ∧ put e i s = j) ↔ _
  have putEq : put e i = Outline.shortPoint sel b.sort i := by
    funext s
    cases s
    · simp only [put,e,stage,h.rim,← sort,Outline.shortPoint]
    rfl
  simp only [putEq,ShortBand.cycle_has]
  rfl

end

end VertexDecision.Universal.WideTime
