import VertexDecision.UniversalTileTimeProduct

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

abbrev Hinge := ℤ → ℚ → Slot → Lattice.Member → Diagram
abbrev Check := ℤ → ℚ → Slot → Fin 8 → Build.Test → Bool → Diagram
abbrev Rack := ℤ → ℚ → Slot → Fin 8 → Bool → SocketBlock.Piece → Diagram

def combine (a : Hinge) (b : Check) (c : Rack) : Recipe
  | u,L,z,_,.hinge,m => a u L z m
  | u,L,z,i,.check t,m => b u L z i t m
  | u,L,z,i,.bar l,m => c u L z i l m

def Prompt (D : ℤ → ℚ → Slot → Diagram) : Prop :=
  ∀ {A : Type} {w : A → Word} {u : A → ℤ} {L : A → ℚ} {i j : A → ℕ},
    Zval w u → Qval w L → BNat w i → BNat w j → ∀ f : Fin 6,
    Fast w fun x => ink (D (u x) (L x) (slotAt f (i x) (j x)))

def HingeTime (a : Hinge) := ∀ m, Prompt (fun u L z => a u L z m)
def CheckTime (b : Check) := ∀ i t v, Prompt (fun u L z => b u L z i t v)
def RackTime (c : Rack) := ∀ i l p, Prompt (fun u L z => c u L z i l p)

theorem jointT {a : Hinge} {b : Check} {c : Rack} (ta : HingeTime a) (tb : CheckTime b)
    (tc : RackTime c) : Polynomial (combine a b c) := by
  intro A w u L i j s h r q f k d p
  cases d with
  | hinge => exact ta p s h r q f
  | check t => exact tb k t p s h r q f
  | bar l => exact tc k l p s h r q f

def Fits (d : Diagram) (rim : List V2) (origin : V2) :=
  d.rim.map real2 = rim ∧ real2 d.origin = origin

def HingeFit (a : Hinge) :=
  ∀ {u : ℤ} {L : ℚ} (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) z m,
    let t := Device.hinge h large big z m
    Fits (a u L z m) t.centered t.origin

def CheckFit (b : Check) :=
  ∀ {u : ℤ} {L : ℚ} (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) z i t v,
    let p := Device.comparison h large big z i t v
    Fits (b u L z i t v) p.centered p.origin

def RackFit (c : Rack) :=
  ∀ {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {L : ℚ} (h : 0 < u)
    (large : 10^9 ≤ u) (big : 40000 ≤ L) (j : Brace.Job Q) p e,
    let t := (Beam.socket (h:=h) large big j p e).val
    Fits (c u L j.slot j.num j.long p) t.rim t.origin

end VertexDecision.Universal.TileTime
