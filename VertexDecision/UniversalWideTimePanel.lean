import VertexDecision.UniversalWideTimeFit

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



open TileTime (Scene Stations loaded loadedT readRoles sourceReady StationMatch roles)
open StationTime (recipe stationT station_ok)

def insert (x : Word) : BaseData (Stamp.job x) := TileTime.supplyAt x (TileTime.material recipe x)

def panel (x : Word) : BaseData (Stamp.job x) :=
  Prong.Time.update (sourceOrder x) (Decor.select x) (Printer.span x) (loaded x) (insert x)

def ink (x : Word) : BaseData (Stamp.job x) :=
  Stamp.template x (roles loaded x) (panel x)

def product (x : Word) := Decor.Time.finished x (ink x)

theorem insertT : Fast id fun x => (insert x).input :=
  TileTime.supplyAtT (TileTime.materialT stationT)

theorem panelT : Fast id fun x => (panel x).input :=
  Prong.Time.updateT (p:=sourceOrder) (f:=Decor.select) (r:=insert)
    sourceReady (readRoles loadedT) scaleT spanT Decor.Time.originalsT (fun _ => rfl) Stamp.jobT insertT

theorem inkT : Fast id fun x => (ink x).input :=
  Stamp.templateT (r:=panel) loadedT panelT

theorem assemblyT : Fast id fun x => (product x).output :=
  Decor.Time.finishedT (s:=ink) inkT

theorem insert_eq (x : Word) : TileTime.onStations x (insert x) :=
  TileTime.prepared (ample x) (TileTime.configured x) (TileTime.material recipe x)
    (sourceOrder x) (Decor.select x) (station_ok x)

theorem certified {m n : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} {L : ℚ}
    {a : Wire.Sheet u h Q → Bool} (big : 40000 ≤ L) (s : Stations L a)
    (p : PrintOrder (Wire.route u h Q).board) (f : Decor.Weld p.data.D → Bool)
    (r : BaseData (TileTime.work p f)) (e : StationMatch big s p f r) :
    Complete (TileTime.work p f) u (Decor.rankedRole p Decor.active)
      (Wide.entry big s p) (Prong.Time.update p f L a r) := by
  have m := Prong.Time.complete big s p f r e
  exact ⟨fun i g => m.1 i g,fun k b g => m.2 k b g⟩

theorem panel_eq (x : Word) :
    Complete (Stamp.job x) (scale x) (Decor.powered x)
      (Wide.entry (ample x) (TileTime.configured x) (sourceOrder x)) (panel x) :=
  certified (a:=loaded x) (ample x) (TileTime.configured x) (sourceOrder x)
    (Decor.select x) (insert x) (insert_eq x)

end VertexDecision.Universal.WideTime
