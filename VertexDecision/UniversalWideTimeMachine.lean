import VertexDecision.UniversalWideTimePanel
import VertexDecision.UniversalWideOutput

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



def compiled (x : Word) := Wide.base (ample x) (TileTime.configured x) (sourceOrder x)
  (Decor.printed x) (Printer.tree x) (Decor.unique_slots x) (f:=Decor.select x) (Decor.selected x)

theorem print_exact {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} {L : ℚ}
    {a : Wire.Sheet u h Q → Bool} (big : 40000 ≤ L) (s : TileTime.Stations L a)
    (p : PrintOrder (Wire.route u h Q).board) (z : Sound p.data.D) (t : p.data.D.graph.Tree)
    (c : Exclusive.Clear p.data.D.pins) (f : Decor.Weld p.data.D → Bool)
    (mode : ∀ w, Decor.rankedRole p Decor.active (Decor.main f w false) = true ∧
      Decor.rankedRole p Decor.active (Decor.main f w true) = false)
    (r : BaseData (TileTime.work p f))
    (ok : Complete (TileTime.work p f) u (Decor.rankedRole p Decor.active) (Wide.entry big s p) r) :
    Stamp.Exact p.data f
      (Stamp.paint (TileTime.work p f) z (Decor.rankedRole p Decor.active)
        (Decor.rankedRole p a) L r)
      (Wide.base big s p z t c mode) c :=
  matched (q:=TileTime.work p f) (u:=u) (L:=L) (flag:=Decor.rankedRole p Decor.active)
    ((Fabric.connectors h Q).index p) h big (Decor.rankedRole p a) (Wide.entry big s p)
    z t c (fun w => (mode w).1) (Stamp.indexed (Fabric.connectors h Q) p Stamp.ordered) r ok

theorem ink_eq (x : Word) :
    Stamp.Exact (Printer.supply x) (Decor.select x) (ink x) (compiled x) (Decor.unique_slots x) :=
  print_exact (a:=TileTime.loaded x) (ample x) (TileTime.configured x) (sourceOrder x)
    (Decor.printed x) (Printer.tree x) (Decor.unique_slots x)
    (Decor.select x) (Decor.selected x) (panel x) (panel_eq x)

theorem assembly_ok (x : Word) : (product x).agrees (Wide.assembly x) :=
  Stamp.agreeAt (Printer.supply x) (Decor.select x) (ink x) (compiled x)
    (Decor.unique_slots x) (ink_eq x) (Decor.printed x) (Printer.tree x) (Printer.reaches x).choose
    (ample x) (Wide.data x)

theorem machine :
    ∃ (M : Machine) (d j : ℕ), ∀ x : Word, ∃ t tape,
      t ≤ powerBound d j x.length ∧ runInput M t x = some (true,tape) ∧
      tape.output = (product x).output ∧ (product x).agrees (Wide.assembly x) := by
  obtain ⟨M,d,j,g⟩ := singleTape assemblyT
  refine ⟨M,d,j,fun x => ?_⟩
  obtain ⟨t,y,v,l,e⟩ := g x
  exact ⟨t,y,v,l,e x rfl,assembly_ok x⟩

end VertexDecision.Universal.WideTime
