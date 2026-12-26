import VertexDecision.UniversalTileTimeKit
import VertexDecision.UniversalManufacture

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

variable {p : ∀ i, Lattice.Address (Q i)} {k : ∀ i, Lattice.Parts (Q i)}
  {i : ∀ j, Sheet (u j) (h j) (Q j)}

def want : Build.Device × Fin 6 × Fin 8 → Bool
  | (.hinge,_,_) => true
  | (.bar _,_,_) => false
  | (.check _,k,t) => PhysicalCheck.hand (slotAt k 0 0) t

theorem want_eq {m n : ℕ} {Q : Fin m → Equation (Fin n)} (p : Lattice.Address Q) :
    want (p.val.dev,p.val.addr.1,p.val.port.num) = Device.want p := by
  change want (p.val.dev,(Tap.serial p.val.port.slot).1,p.val.port.num) = _
  unfold Device.want
  cases p.val.dev <;> cases p.val.port.slot <;> rfl

theorem wantT (t : Fast w fun j => tapName (p j)) : Bit w fun j => Device.want (p j) := by
  have v : Small w fun i => (p i).val.addr.1 := byPairs (left (left t))
  have num : Small w fun i => (p i).val.port.num :=
    byPairs (left (right (right (right (left t)))))
  have d := devSmall (p:=fun i => (p i).val) t
  exact ((d.prod (v.prod num)).post fun y => [want y]).change fun i => congrArg List.singleton (want_eq _)

def selected (d : Build.Device) :=
  (faces (Lattice.Pieces d)).filter fun y => Brace.set d y (Brace.adjust d y false)

theorem selectedT (t : Fast w fun i => partName (k i)) :
    Bit w fun i => Brace.set (k i).1.val.dev (k i).2 (Brace.adjust (k i).1.val.dev (k i).2 false) := by
  have dev := devSmall (p:=fun x => (k x).1.val) (left t)
  have rows : Rows w (fun x => selected (k x).1.val.dev) (fun _ => Lattice.Time.label) :=
    dev.post (fun d => encodeList ((selected d).map Lattice.Time.label))
  refine (Rows.member rows (fun _ => labelInj) (fun x => (k x).2) (right t)).change fun x => ?_
  simp [selected,faces]

def raw {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} :
    Sheet u h Q → Bool := Brace.preset Beam.defaultSense

theorem rawT (t : Fast w fun j => Printer.name (i j)) :
    Bit w fun j => raw (i j) := by
  apply bySum (i:=i) (c:=fun _ => frameName) (d:=fun _ => partName)
    (f:=fun _ r => [raw r]) t
  · intro B v j y _ q
    apply bySum (i:=y) (c:=fun _ => spineName) (d:=fun _ => extraName)
      (f:=fun x r => [raw (u:=u (j x)) (h:=h (j x)) (Q:=Q (j x)) (.inl r)]) q
    · exact fun _ _ _ _ => Fast.const [false]
    intro C c l z _ r
    apply bySum (i:=z) (c:=fun _ => prod siteCode fun b => [b]) (d:=fun _ => leadName)
      (f:=fun x k => [raw (u:=u (j (l x))) (h:=h (j (l x))) (Q:=Q (j (l x)))
        (.inl (.inr k))]) r
    · exact fun _ _ _ _ => Fast.const [false]
    exact fun _ y _ s => wantT (p:=fun x => (y x).1) (left s)
  exact fun _ y _ s => selectedT (k:=y) s

def preset {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u} :
    Sheet u h Q → Bool := Beam.finalSense

end VertexDecision.Universal.TileTime
