import VertexDecision.UniversalBeamReady
import VertexDecision.UniversalDeviceInstall
import VertexDecision.UniversalRegularOutput

noncomputable section
namespace VertexDecision.Universal.Beam
open Flare Ten.End
open PhysicalHinge (cycle occurs take_map nine ten)
open Lock.Plate (Perimeter)
open Supply.Bank (edge input)
open VertexDecision.Universal.Lattice (At read unit rate)
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option Elab.async false
variable {d δ : ℝ} {u : ℤ} {h : 0 < u}
open Trace Trace.Build
open VertexDecision.Array (Equation)
open Wire (Sheet route)
open Brace (Job Inside)
open SocketBlock (Piece)
open scoped Classical
set_option synthInstance.maxSize 16384
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {L : ℚ}

def defaultSense : Sheet u h Q → Bool
  | .inl (.inr (.inr l)) => Device.want l.1
  | _ => false

theorem tiny (large : 10^9 ≤ u) : rate u ^ 2 ≤ 1/10000000000 := by
  obtain ⟨l,k⟩ := Lattice.tiny large
  exact (pow_le_pow_left₀ l.le k 2).trans (by norm_num)

theorem heads (large : 10^9 ≤ u) (big : 40000 ≤ L) :
    Regular.Heads L (Brace.preset (defaultSense (u:=u) (h:=h) (Q:=Q))) := by
  intro j b
  by_cases t : Device.supported j.1
  · exact ⟨_,Device.mounted large big j t (fun _ => rfl)⟩
  rcases j with ⟨⟨⟨⟨z,i,v⟩,d,f,g⟩,r⟩,w⟩
  change v = true at r
  subst v
  change z.used (n+3*m) at f
  change Build.code Q z i = some d at g
  cases d with
  | hinge => exact (t (.inl rfl)).elim
  | check k => exact (t (.inr ⟨k,rfl⟩)).elim
  | bar long =>
    exact bar (Q:=Q) (h:=h) ⟨z,i,long,f,g⟩ big (Device.range large big) (tiny large)
      defaultSense w b

open Bloom.Search.Binary.Gen Complexity
open Regular (Output)
open Lattice.Time.SourceTable (pos)

def output (x : Word) : Output x :=
  Regular.draw x (heads (Q:=(Lattice.Time.SourceTable.grid x).equations)
    (h:=pos x) (Lattice.Time.SourceTable.big x) (Printer.ample x))

def board (x : Word) := Output.kit (output x)

theorem small (x : Word) (i : Decor.Plates x) : ((board x).list i).length ≤ 10 :=
  Output.sides (output x) i

theorem recover (x : Word) {f} (p : (board x).Placed f) : ∃ v, (Binary.parse x).2.eval v :=
  Output.sound (output x) p

end VertexDecision.Universal.Beam
