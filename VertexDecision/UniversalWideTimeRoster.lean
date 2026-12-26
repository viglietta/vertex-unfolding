import VertexDecision.UniversalWideTimeTyped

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

abbrev Slip (A : Pins U K R) (sel : Nonroot A.strip.root → Fin 3) :=
  Records (Low (R:=R)) A.WallIndex A.Bottom U sel

structure Roster (A : Pins U K R) {sel : Nonroot A.strip.root → Fin 3}
    (d : Slip A sel) (task : Prop) where
  G : Links A.Tile (Nonroot A.strip.root)
  tree : G.Tree
  order : Ordinary A.WallIndex sel → Bool
  L : ℝ
  which : Ordinary A.WallIndex sel → Row → Bool → Bool
  ready : A.strip.Parameters A.sideLabel sel order A.stripBase A.tile_count
    (Alg.embed ∘ d.pos) Parameters.tipIndex which G d.m d.q d.t (4*L) rationals (fun i => d.rank i)
  price : Prices d.bits (Alg.embed ∘ d.pos) d.m d.q d.t (fun i => d.rank i)
  metric : ∃ C, A.congruent C (outlineFloor (Alg.embed ∘ d.pos)) ∧ (A.Paper C ↔ task)
  wide : 8*(1+4*L) ≤ (d.t:ℝ)
  listed : d.Listed (A.strip.coreUses A.sideLabel sel order A.stripBase A.tile_count)
  full : d.net.Complete
  graph : d.net.G = A.strip.structureGraph A.sideLabel G sel order
  cut : d.net.s = splitEdge A.sideLabel sel
  rim : d.rim = Cap.Outline.socket sel

namespace Roster
variable {d : Slip A sel} {task : Prop} (h : Roster A d task)

def core : A.StripCore :=
  ⟨sel,h.G,h.tree,h.order,Alg.embed ∘ d.pos,d.m,d.q,d.t,h.L,h.which,fun i => d.rank i,h.ready⟩

theorem spec : d.printer.Spec (A.strip.structureGraph A.sideLabel h.G sel h.order)
    (splitEdge A.sideLabel sel)
    (A.strip.coreFace A.sideLabel sel h.order A.stripBase A.tile_count h.core.p)
    (rimPos sel h.core.p) h.core.rank h.core.M h.core.q h.core.t :=
  h.listed.spec h.full h.graph h.cut h.core.p (fun _ => rfl)
    (fun _ _ => by rw [h.rim]; rfl) (fun _ => rfl) rfl rfl rfl

end Roster

end

end VertexDecision.Universal.WideTime
