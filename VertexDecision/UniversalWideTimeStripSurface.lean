import VertexDecision.UniversalWideTimeStripTime
import VertexDecision.UniversalWideTimeFlip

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

abbrev Stage {U K R : Type} {A : Cap.Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore) :=
  Expansion (CoreV (Low (R:=R)) A.WallIndex A.Bottom c.sel)
    (CoreF U A.WallIndex c.sel) (UnitDisk A.WallIndex c.sel)

structure Transfer where
  kit : Folio
  mirror : Reversal kit
  base : (flipped mirror).StripCore
  packet : Stage base
  full : Full packet

def encoded (t : Transfer) := packed t.packet
def result (t : Transfer) := extension t.packet

theorem assembleT : Fast encoded fun t => Binary.table (result t) :=
  extensionT (e:=Transfer.packet) (Fast.self _) Transfer.full

theorem integerMachine :
    ∃ (M : Machine) (d j : ℕ), ∀ y : Word, ∃ t tape,
      t ≤ powerBound d j y.length ∧ runInput M t y = some (true,tape) ∧
      ∀ i : Transfer, y = encoded i → tape.output = Binary.table (result i) :=
  singleTape assembleT

theorem sameTable {V F D : Type} (e : Expansion V F D)
    {u u' : DecidableEq V} {k k' : DecidableEq D} :
    @extension V F D e u k = @extension V F D e u' k' := by
  rw [Subsingleton.elim u u',Subsingleton.elim k k']

theorem sameRepresentation {V F D : Type} (e : Expansion V F D)
    {u u' : DecidableEq V} {k k' : DecidableEq D} {P : Instance}
    (t : (@extension V F D e u k).Represents P) :
    (@extension V F D e u' k').Represents P :=
  (sameTable (u:=u) (k:=k) (u':=u') (k':=k') e) ▸ t

theorem shortenedProjection {s : Folio} (b : Reversal s)
    {C : s.kit.Flag → Flare.V2}
    {X : ℝ → (flipped b).Bottom → Flare.V2} {p : ℝ → (flipped b).Bottom → Flare.V3}
    {δ : ℝ → ℝ} {u : s.req.job.Post → ℝ}
    (up : (flipped b).UprightFamily X p δ u)
    (metric : ∀ d, (flipped b).congruent C (p d))
    {n : ℕ} (small : ∀ i, (s.kit.list i).length ≤ n) :
    ∃ (t : Transfer) (P : Instance) (i : s.req.job.Post ↪ P.F),
      t.kit = s ∧ HEq t.mirror b ∧ (result t).Represents P ∧
      P.smallPlates n ∧ Fintype.card P.F + Fintype.card P.N + 5253 = 15057 * Fintype.card s.kit.Flag ∧
      (P.selection i ↔ (flipped b).Paper C) ∧ P.preserves i := by
  obtain ⟨c,d,_,eq,_,_⟩ := up.strip_prepare 1
  have m : (flipped b).congruent C (outlineFloor c.p) := by rw [eq]; exact metric d
  obtain ⟨e,P,i,v,h,ok,count,read,keep⟩ :=
    shortRecords c n (fun i => (s.kit.sides i).trans (small i)) (privateSide b) m
  refine ⟨⟨s,b,c,e,v⟩,P,i,rfl,HEq.rfl,?_,ok,count,read,keep⟩
  exact sameRepresentation e h

end

end VertexDecision.Universal.WideTime
