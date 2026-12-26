import VertexDecision.UniversalTileTimeCertified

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

open Param (constant negQ)
variable {p q : A → P2} {x : A → XY} {l : A → List P2}

def rational (u : ℤ) (x : XY) : P2 := ((x.1:ℚ) / unit u,(x.2:ℚ) / unit u)

def centered (o : P2) (ps : List P2) : Diagram := ⟨ps.map (o + ·),o⟩

theorem realAdd (p q : P2) : real2 (p+q) = real2 p + real2 q := by simp [real2]
theorem realSub (p q : P2) : real2 (p-q) = real2 p - real2 q := by simp [real2]
theorem realNeg (p : P2) : real2 (-p) = -real2 p := by simp [real2]

theorem rational_eq (u : ℤ) (x : XY) :
    real2 (rational u x) = Lattice.read u x := by
  simpa [place,atCorner,real2,Lattice.read,rational,Prod.ext_iff] using place_eq u 0 x

theorem centered_eq {o : P2} {ps : List P2} {u : ℤ} (d : Device.Raw u)
    (a : real2 o = d.origin) (b : ps.map real2 = d.rim) :
    Fits (centered o ps) d.centered d.origin := by
  refine ⟨?_,a⟩
  rw [Device.Raw.centered,← b]
  simp only [centered,List.map_map,Function.comp_def,realAdd,a,Device.Raw.move]

theorem pointAdd (a : ReadPoint w p) (b : ReadPoint w q) :
    ReadPoint w fun i => p i + q i :=
  (addQ (left a) (left b)).pair (addQ (right a) (right b))

theorem pointSub (a : ReadPoint w p) (b : ReadPoint w q) :
    ReadPoint w fun i => p i - q i :=
  (subQ (left a) (left b)).pair (subQ (right a) (right b))

theorem pointNeg (a : ReadPoint w p) : ReadPoint w fun i => -p i :=
  (negQ (left a)).pair (negQ (right a))

theorem rationalT (hu : Zval w u) (r : Point w x) :
    ReadPoint w fun i => rational (u i) (x i) := by
  have k := mulQ hu hu
  have f := mulQ (constant 20000000000000000000) (mulQ k k)
  exact (divQ r.fst f).pair (divQ r.snd f)

theorem centeredT (a : ReadPoint w p) (b : Fast w fun i => UniversalRun.outline (l i)) :
    Fast w fun i => ink (centered (p i) (l i)) := by
  have r : Rows w l (fun _ => xy) := b
  have v := Rows.map (f:=fun i y => p i + y) (d:=fun _ => xy) r
    (fun j y t q => pointAdd (p:=fun i => p (j i)) (q:=y) (a.via j t) q)
  exact v.pair a

end VertexDecision.Universal.TileTime
