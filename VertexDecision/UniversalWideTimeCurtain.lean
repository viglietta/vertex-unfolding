import VertexDecision.UniversalWideTimeAnchor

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


def bundleDoc (d : Slip A sel) (g : Disk → Fin 3) (i : Disk) :=
  let z := d.printer.frames i
  document z (g i) (z.seam d.printer.rows) (beacons d i)

def roofTip (d : Slip A sel) (g : Disk → Fin 3) (i : Disk) := Alg.embed (bundleDoc d g i).tip

theorem Roster.readyPacketT (g : Disk → Fin 3) :
    ∃ b : Batch Disk, b.sort = d.printer.order ∧
      h.core.Scheduled h.core.allowance b ∧
      (∀ i, h.core.t ≤ b.t i) ∧
      ShortBand.Global h.core.M h.core.q Wall (rimPos sel h.core.p) h.core.rank b g (roofTip d g) ∧
      ∀ i k, Alg.embed (patchPoint (bundleDoc d g i) k) =
        (ShortBand.profile b g i).pos (b.t i) (roofTip d g i) k := by
  obtain ⟨b,sort,t,sched,f⟩ := h.batch
  have v := sched.1.1
  have near (i : Disk) : (ShortBand.profile b g i).Close (b.t i) :=
    ShortBand.Profile.close_of_batch v h.core.ready.core.frame h.ceiling
      (roomSize h.ready.clear).2 i (sched.room i) _
  have hit (i : Disk) : (ShortBand.profile b g i).Works (b.t i) (roofTip d g i) ∧
      ∃ j : Fin 29, roofTip d g i = (b.chart i).candidate h.core.q (1000*h.core.M*b.t i) j := by
    obtain ⟨c,a,e⟩ := f i
    have n := near i
    have ok := (v.ready i).valid
    have p := v.positive i
    unfold ShortBand.profile at n ⊢
    rw [e,t] at n ⊢
    rw [e] at ok
    rw [t] at p
    exact chosenTip a (g i) ((d.printer.frames i).seam d.printer.rows) p ok n
  have large (i) : h.core.t ≤ b.t i := by
    simp only [t,beacons,Rat.cast_pow,Rat.cast_ofNat,pow_mul]
    exact h.spread.1.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (Nat.succ_ne_zero _))
  refine ⟨b,sort,sched,large,⟨v,fun i => (hit i).1,near,fun i => (hit i).2⟩,?_⟩
  intro i k
  obtain ⟨c,a,e⟩ := f i
  unfold ShortBand.profile
  rw [e,t]
  exact printCheck a (g i) _ _ k

end

end VertexDecision.Universal.WideTime
