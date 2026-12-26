import VertexDecision.UniversalTileTimeSense
import VertexDecision.UniversalStampSource

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding
open SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexMachine VertexMachine.UniversalRun VertexMachine.Board VertexDecision.Scan

noncomputable section
namespace VertexDecision.Universal.TileTime
open Flare Trace Trace.Build Tilt Fabric Distance
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Regular (simple Arrives socket other reaches cell edge)
open Wire (Sheet route)
open Printer
open VertexDecision.Universal.Lattice.Time (Point)
open scoped Classical

variable {A B : Type} {w : A → Word} {v : B → Word} {u : A → ℤ}
  {h : ∀ i, 0 < u i} {n m : A → ℕ} {Q : ∀ i, Fin (m i) → Equation (Fin (n i))}
  {z : ∀ i, Distance.Block (Q i)} {e : ∀ i, Rail (u i) (h i) (Q i)}

section
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}

def blockName : Distance.Block Q → Word := sum gridCode siteCode
def railName : Rail u h Q → Word := sum latticeCode (sum siteCode leadName)

def blocks (Q : Fin m → Equation (Fin n)) : Listing (Distance.Block Q) :=
  (grids (n+3*m)).sum (sites Q)

def rails (h : 0 < u) (Q : Fin m → Equation (Fin n)) : Listing (Rail u h Q) :=
  (rods (n+3*m)).sum ((sites Q).sum (leadList u h Q))

end

structure Ready (w : A → Word) {n m : A → ℕ} {u : A → ℤ} (h : ∀ i, 0 < u i)
    (Q : ∀ i, Fin (m i) → Equation (Fin (n i))) : Prop where
  size : Len w fun i => n i+3*m i
  nodes : Given w (fun i => blocks (Q i)) (fun _ => blockName)
  rods : Given w (fun i => rails (h i) (Q i)) (fun _ => railName)

theorem ready (a : EquationTime w Q) (h : ∀ i, 0 < u i) : Ready w h Q :=
  ⟨dim a,Given.alt (gridList (dim a)) (sitesT a),
    Given.alt (latticeList (dim a)) (Given.alt (sitesT a) (leadsT a h))⟩

theorem via (a : Ready w h Q) (j : B → A) (hw : Fast v fun i => w (j i)) :
    Ready v (fun i => h (j i)) (fun i => Q (j i)) :=
  ⟨a.size.via j hw,Rows.via a.nodes j hw,Rows.via a.rods j hw⟩

theorem edgeT (a : Fast w fun i => railName (e i)) :
    Fast w fun i => Printer.name (edge (e i)) := by
  apply bySum (i:=e) (c:=fun _ => latticeCode) (d:=fun _ => sum siteCode leadName)
    (f:=fun _ r => Printer.name (edge r)) a
  · exact fun _ _ _ b => (Fast.const [false,false,true]).cat b
  intro B v j y _ b
  apply bySum (i:=y) (c:=fun _ => siteCode) (d:=fun _ => leadName)
    (f:=fun i r => Printer.name (edge (.inr r : Rail (u (j i)) (h (j i)) (Q (j i))))) b
  · exact fun k _ _ p => (Fast.const [false]).cat (linkNameT (fun i => h (j (k i))) p)
  exact fun _ _ _ p => (Fast.const [false]).cat (tailNameT p)

theorem cellT (h : ∀ i, 0 < u i) (a : Fast w fun i => blockName (z i)) :
    Fast w fun i => Printer.name (cell (h i) (z i)) := by
  apply bySum (i:=z) (c:=fun _ => gridCode) (d:=fun _ => siteCode)
    (f:=fun i r => Printer.name (cell (h i) r)) a
  · exact fun _ _ _ b => (Fast.const [false,false,false]).cat b
  exact fun j _ _ b => (Fast.const [false]).cat (tileNameT (fun i => h (j i)) b)

end VertexDecision.Universal.TileTime
