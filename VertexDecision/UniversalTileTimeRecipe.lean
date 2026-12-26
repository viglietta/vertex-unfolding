import VertexDecision.UniversalTileTimeMaterial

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

open VertexDecision.Universal.Lattice (Pieces)
open VertexDecision.Universal.Lattice.Time (label)

structure Diagram where
  rim : List P2
  origin : P2

def ink (r : Diagram) := pairWords (UniversalRun.outline r.rim) (xy r.origin)
abbrev Recipe := ℤ → ℚ → Slot → Fin 8 → (d : Build.Device) → Pieces d → Diagram

abbrev Part := Σ d : Build.Device, Pieces d

def partCode (p : Part) := pairWords (VertexMachine.key (deviceNumber p.1)) (label p.2)

theorem part_inj : Function.Injective partCode := by
  have g : Function.Injective deviceNumber := Function.LeftInverse.injective deviceOfNumber_ok
  exact sigma_inj (Z:=Pieces) (c:=fun d => VertexMachine.key (deviceNumber d)) (z:=fun _ => label)
    (fun _ _ h => g (key_inj h)) (fun _ => labelInj)

section
variable {m n : ℕ} {Q : Fin m → Equation (Fin n)}

def part (p : Lattice.Parts Q) : Part := ⟨p.1.val.dev,p.2⟩

def piece (r : Recipe) (u : ℤ) (L : ℚ) (p : Lattice.Parts Q) : Diagram :=
  r u L p.1.val.port.slot p.1.val.port.num p.1.val.dev p.2

def record (Q : Fin m → Equation (Fin n)) (r : Recipe) (u : ℤ) (L : ℚ) : Insert Q where
  rim p := (piece r u L p).rim
  origin p := (piece r u L p).origin

end

def Polynomial (r : Recipe) : Prop :=
  ∀ {A : Type} {w : A → Word} {u : A → ℤ} {L : A → ℚ} {i j : A → ℕ},
    Zval w u → Qval w L → BNat w i → BNat w j →
    ∀ (f : Fin 6) (k : Fin 8) (d : Build.Device) (p : Pieces d),
    Fast w fun x => ink (r (u x) (L x) (slotAt f (i x) (j x)) k d p)

variable {p : ∀ i, Lattice.Parts (Q i)} {L : A → ℚ}

theorem partSmall (t : Fast w fun i => partName (p i)) : Small w fun i => part (p i) := by
  let : Fintype Build.Device := Fintype.ofInjective deviceNumber
    (Function.LeftInverse.injective deviceOfNumber_ok)
  exact Small.injection part_inj ((right (left t)).pair (right t))

theorem pieceT {r : Recipe} (g : Polynomial r) (a : Zval w u) (b : Qval w L)
    (t : Fast w fun i => partName (p i)) : Fast w fun i => ink (piece r (u i) (L i) (p i)) := by
  have q : Fast w fun i => tapCode (p i).1.val := left t
  have m := left q
  have f : Small w fun i => (p i).1.val.addr.1 := byPairs (left m)
  have i : Len w fun i => (p i).1.val.addr.2.1.val := left (right m)
  have j : Len w fun i => (p i).1.val.addr.2.2.1.val := left (right (right m))
  have k : Small w fun i => (p i).1.val.addr.2.2.2.1 := byPairs (left (right (right (right m))))
  have z := (f.prod (k.prod (partSmall t))) (fun y x =>
    ink (r (u x) (L x) (slotAt y.1 (p x).1.val.addr.2.1.val (p x).1.val.addr.2.2.1.val)
      y.2.1 y.2.2.1 y.2.2.2)) fun y => g a b (Param.castQ i) (Param.castQ j) y.1 y.2.1 y.2.2.1 y.2.2.2
  refine z.change fun x => ?_
  change ink (r (u x) (L x) (readPort (p x).1.val.addr).slot (readPort (p x).1.val.addr).num
    (p x).1.val.dev (p x).2) = _
  rw [readPort_addr]
  rfl

end VertexDecision.Universal.TileTime
