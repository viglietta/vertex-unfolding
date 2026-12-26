import VertexDecision.UniversalWideTimeVectorTime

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


theorem Roster.mirrorAt (i : Disk) :
    let z := d.printer.frames i
    ∃ c : DiskSection.Chart, z.Matches c ∧
      Placed h.core.M h.core.q Wall (rimPos sel h.core.p i) (h.core.rank i) (d.printer.order i)
        (c.vary (c.trial z.q (z.seam d.printer.rows))) := by
  intro z
  obtain ⟨g,ok⟩ := h.ready.space.mounted i
  have r : Ready z.m z.q z.rim g := by
    dsimp only [z]
    rw [h.spec.base]
    exact ok
  have v : Alg.Frame.Border Wall z :=
    ⟨h.ready.core.frame.planar,by dsimp only [z]; rw [h.spec.base]; exact h.ready.core.frame.neighbors i⟩
  have b : |z.mid| ≤ 1/2 := center_bound (h.ready.space.index i).1 (h.ready.space.index i).2
  obtain ⟨c,a⟩ := Alg.Frame.match_exists r h.core.ready.space.big h.core.ready.space.many b
  have p := a.placed v h.spec.represents (a.drift.symm ▸ b)
  dsimp only [z] at p
  rw [h.spec.base] at p
  exact ⟨c,a,p⟩

def entered (d : Slip A sel) (c : DiskSection.Chart) (i : Disk) :=
  let z := d.printer.frames i
  c.vary (c.trial z.q (z.seam d.printer.rows))

theorem Roster.batch :
    ∃ b : Batch Disk, b.sort = d.printer.order ∧
      b.t = (fun i => (beacons d i:ℝ)) ∧
      h.core.Scheduled h.core.allowance b ∧
      ∀ i, ∃ c : DiskSection.Chart, (d.printer.frames i).Matches c ∧ b.chart i = entered d c i := by
  choose c a fit using h.mirrorAt
  let k := fun i => entered d (c i) i
  let t := fun i => (beacons d i:ℝ)
  let H := fun i => 1000*h.core.M*t i
  have p (i) : 0 < t i := by
    simp only [t,beacons,Rat.cast_pow,Rat.cast_ofNat]
    positivity
  have hi (i) : t i < H i :=
    lt_mul_of_one_lt_left (p i) (by linarith only [h.core.ready.space.big])
  choose j ok using fun i => (k i).grid_avoids (p i) (hi i)
    (show 0 < h.core.q by linarith only [h.core.ready.space.many])
  let b : Batch Disk := ⟨d.printer.order,k,t,fun i => (k i).candidate h.core.q (H i) (j i)⟩
  have u : b.Valid h.core.M h.core.q Wall (rimPos sel h.core.p) h.core.rank :=
    ⟨h.ready.space,fit,p,fun i => ⟨H i,hi i,j i,rfl,ok i⟩⟩
  obtain ⟨s,e⟩ := A.strip.allocate A.sideLabel sel h.order h.core.p Parameters.tipIndex h.which
    h.G h.ready.hits
  exact ⟨b,rfl,rfl,⟨⟨u,rfl,fun i => ⟨j i,rfl⟩⟩,s,h.descend (b:=b) s (fun _ => rfl),e⟩,
    fun i => ⟨c i,a i,rfl⟩⟩

end

end VertexDecision.Universal.WideTime
