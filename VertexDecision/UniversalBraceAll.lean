import VertexDecision.UniversalBraceJaw
import VertexDecision.UniversalDeviceWire

noncomputable section
namespace VertexDecision.Universal.Brace
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Bar.Node
open VertexDecision.Universal.Wire (Sheet route)
open VertexDecision.Universal.Lattice (unit)
open Fabric (view course course_step)
open Fabric.Tines (rack rackPoint)
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {up : Bool} {i j : Bar.Node} {x c : XY} {L : ℚ}

open Ten.End
variable {δ : ℝ}

def adjust : (d : Build.Device) → Lattice.Pieces d → Bool → Bool
  | .bar _,.rack _ (.arm _ i),w => if i.val = 16 then true else w
  | _,_,w => w

def preset (base : Sheet u h Q → Bool) := orient (fun i =>
  match i with
  | .inl _ => base i
  | .inr p => adjust p.1.val.dev p.2 (base i))

theorem frame (base : Sheet u h Q → Bool) (i : Wire.Frame u h Q) :
    preset base (.inl i) = base (.inl i) := rfl

theorem good (base : Sheet u h Q → Bool) (p : Lattice.Address Q) :
    Device.Good (preset base) p ↔ Device.Good base p := Iff.rfl

namespace Job
variable (a : Job Q) {k : Sheet u h Q}

def Ready (sense : Sheet u h Q → Bool) :=
  a.Compatible sense ∧ ∀ up b, sense (a.tile h up (.arm b 16)) = true

theorem ready (base : Sheet u h Q → Bool) : a.Ready (preset base) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem mounted (big : 40000 ≤ L) (r : Range (1/(L:ℝ)) δ) (tiny : δ ≤ 1/10000000000)
    {sense : Sheet u h Q → Bool} (ok : a.Ready sense) (up : Bool) (p : Decor.short i = false) :
    ∃ T, Regular.fitsAt sense L (a.tile h up i) T := by
  by_cases endpt : ∃ b, i = .arm b 17
  · obtain ⟨b,rfl⟩ := endpt
    exact ⟨_,a.jaw_fit big r tiny up b (ok.2 up b)⟩
  exact a.installed big ok.1 up p (not_exists.mp endpt)

theorem complete (big : 40000 ≤ L) (r : Range (1/(L:ℝ)) δ) (tiny : δ ≤ 1/10000000000)
    {sense : Sheet u h Q → Bool} (ok : a.Ready sense)
    (rod : ∃ T, Regular.fitsAt sense L (a.pack h .stick) T)
    (cap : ∃ T, Regular.fitsAt sense L (a.pack h .cap) T)
    (z : SocketBlock.Piece) (p : Decor.socketLink z = false) :
    ∃ T, Regular.fitsAt sense L (a.pack h z) T := by
  cases z with
  | rack up i => exact a.mounted big r tiny ok up (i:=i) p
  | stick => exact rod
  | cap => exact cap

end Job

theorem rack_ready (big : 40000 ≤ L) (r : Range (1/(L:ℝ)) δ) (tiny : δ ≤ 1/10000000000)
    (base : Sheet u h Q → Bool) {z : Slot} {num : Fin 8} {long : Bool}
    (used : z.used (n+3*m)) (eq : Build.code Q z num = some (.bar long))
    (up : Bool) (i : Bar.Node) (p : Decor.short i = false) :
    ∃ T, Regular.fitsAt (preset base) L (Device.pass h (Lattice.address used eq)
      (SocketBlock.Piece.rack up i)) T :=
  let a : Job Q := ⟨z,num,long,used,eq⟩
  a.mounted big r tiny (a.ready base) up p

end VertexDecision.Universal.Brace

