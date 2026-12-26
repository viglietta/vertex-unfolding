import VertexDecision.UniversalBracePins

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

theorem tip_local (up : Bool) (j : Bar.Node) (b : j ≠ .stem)
    (p : Decor.short (Bar.parent j) = true) :
    Fabric.localAt up (Bar.parent j) (SocketBlock.post up j) =
      Trunk.post 1 (course up (Bar.parent j)) 0 := by
  cases j with
  | stem => contradiction
  | fork => cases up <;> decide
  | inlet => contradiction
  | arm l k =>
    fin_cases k
    all_goals try contradiction
    all_goals cases up <;> cases l <;> decide

theorem enlarge (u : ℤ) (p q : Pt) :
    Fabric.enlarge u (Trunk.post 1 p q) = Trunk.post u p q := by
  ext <;> simp [Fabric.enlarge,Trunk.post,Trunk.middle,Lattice.grid,Lattice.along,
    Lattice.fortieths,Lattice.factor,Bar.scale] <;> ring

theorem near_axes (h : 0 < u) (c : XY) (up flip : Bool) (i : Bar.Node)
    (p : Decor.short i = true) :
    (Fabric.socket up i p u c).axes flip (atPin u c up i) =
      view (course_step up i) flip false := by
  have g : Fabric.localAt up i (SocketBlock.post up i) = Trunk.post 1 0 (course up i) :=
    sub_sub_cancel _ _
  have z : atPin u c up i = c + Fabric.enlarge u (Fabric.originAt up i) +
      Trunk.post u 0 (course up i) := by
    rw [atPin,rackPoint,Fabric.transport up i,g,enlarge]
  rw [Fabric.Packet.axes,z]
  have k := Regular.near_end (course_step up i) h
  simp only [Fabric.socket,Fabric.Packet.far,Fabric.control,ite_true,add_right_inj,k,decide_false]

theorem far_axes (_h : 0 < u) (c : XY) (up flip : Bool) (i : Bar.Node) (b : i ≠ .stem)
    (p : Decor.short (Bar.parent i) = true) :
    (Fabric.socket up (Bar.parent i) p u c).axes flip (atPin u c up i) =
      view (course_step up (Bar.parent i)) flip true := by
  have z : atPin u c up i = c + Fabric.enlarge u (Fabric.originAt up (Bar.parent i)) +
      Trunk.post u (course up (Bar.parent i)) 0 := by
    rw [atPin,rackPoint,Fabric.transport up (Bar.parent i),tip_local up i b p,enlarge]
  rw [Fabric.Packet.axes,z]
  simp only [Fabric.socket,Fabric.Packet.far,Fabric.control,ite_true,decide_true]

namespace Job
variable (a : Job Q) {k : Sheet u h Q}

def axes (h : 0 < u) (k : Sheet u h Q) (v : Decor.active k = true) (flip : Bool) (x : XY) :=
  ((Fabric.connectors h Q).part k v).axes flip x

theorem out_axes (h : 0 < u) (up flip : Bool) (i : Bar.Node)
    (p : Decor.active (a.tile h up i) = true) :
    axes h _ p flip (a.pin u up i) = view (course_step up i) flip false :=
  near_axes h (a.hub u up) up flip i p

theorem in_axes (h : 0 < u) (up flip : Bool) (i : Bar.Node) (b : i ≠ .stem)
    (p : Decor.active (a.tile h up (Bar.parent i)) = true) :
    axes h _ p flip (a.pin u up i) = view (course_step up (Bar.parent i)) flip true :=
  far_axes h (a.hub u up) up flip i b p

end Job

end VertexDecision.Universal.Brace

