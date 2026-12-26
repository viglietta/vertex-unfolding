import VertexDecision.UniversalFabricMount

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

namespace Tines
variable {L : ℝ} {u : ℤ} {v : XY}

def inlet (up : Bool) : Pt := if up then (0,1) else (0,-1)
theorem near (up : Bool) : step 0 (inlet up) := by cases up <;> decide

def rack (up flip : Bool) := view (near up) flip false

def rackShift (up flip : Bool) (u : ℤ) (c : XY) :=
  (71/8:ℝ) • (rack up flip).v - Lattice.read u c

def rackPoint (u : ℤ) (c : XY) := Bar.point (Bar.scale (u^4)) c

def reflect (up : Bool) (x : XY) := if up then Bar.upside x else x

theorem rackRead (hu : 0 < u) (c : XY) (v : XY) (up flip : Bool) :
    atCorner (rackShift up flip u c) (unit u)⁻¹ (rackPoint u c v) =
      (71/8:ℝ) • (rack up flip).v + (1/10000000:ℝ) • realPt v := by
  have h : (0:ℝ) < u := by exact_mod_cast hu
  ext <;> simp [atCorner,rackShift,rackPoint,Lattice.read,Bar.point,Bar.scale,
    Lattice.unit_eq,realPt] <;> field_simp <;> ring

theorem rackCorner (L : ℝ) (hu : 0 < u) (c : XY) (up flip : Bool)
    (i : Option Bool) :
    let k := i.elim Bar.Node.fork (fun b => Bar.Node.arm b 0)
    let j := i.map (fun b => xor b (xor up flip))
    atCorner (rackShift up flip u c) (unit u)⁻¹
      (rackPoint u c (SocketBlock.post up k)) = point (rack up flip) L (pin j) := by
  intro k j
  rw [rackRead hu,chosen]
  rcases i with _|(_|_) <;> cases up <;> cases flip <;> ext <;>
    norm_num [rack,ray,level,view,hand,shaft,across,Trunk.transverse,realPt,inlet,
      j,k,SocketBlock.post,Bar.upside,Bar.joint,Bar.hand,Bar.line]

theorem rack_core (big : 40000 ≤ L) (hu : 0 < u) (c : XY) (up flip : Bool)
    (hv : v ∈ Bar.tile 0 (-8)) :
    atCorner (rackShift up flip u c) (unit u)⁻¹ (rackPoint u c (reflect up v)) ∈
      base (rack up flip) L := by
  let y := (8:ℝ) • (rack up flip).v + (1/10000000:ℝ) • realPt (reflect up v)
  have h : |y.1| ≤ 1/5 ∧ |y.2| ≤ 1/5 := by
    simp only [Bar.tile,Bar.box,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> cases up <;>
      norm_num [y,reflect,rack,view,hand,inlet,shaft,realPt,Bar.upside]
  rw [rackRead hu]
  have e : (71/8:ℝ) • (rack up flip).v + (1/10000000:ℝ) • realPt (reflect up v) =
      level (rack up flip) + y := by ext <;> simp [level,y] <;> ring
  rw [e]
  exact square big (near up) flip h.1 h.2

theorem rack_base (big : 40000 ≤ L) (hu : 0 < u) (c : XY) (up flip : Bool)
    (hv : v ∈ SocketBlock.corners up .fork) :
    atCorner (rackShift up flip u c) (unit u)⁻¹ (rackPoint u c v) ∈
      base (rack up flip) L := by
  have arr : SocketBlock.corners up .fork =
      SocketBlock.post up .fork :: SocketBlock.post up (.arm true 0) ::
      SocketBlock.post up (.arm false 0) :: (Bar.tile 0 (-8)).map (reflect up) := by
    cases up <;> rfl
  rw [arr] at hv
  simp only [List.mem_cons] at hv
  rcases hv with rfl|rfl|rfl|h
  · erw [rackCorner L hu c up flip none]
    exact contains _ _ _
  · erw [rackCorner L hu c up flip (some true)]
    exact contains _ _ _
  · erw [rackCorner L hu c up flip (some false)]
    exact contains _ _ _
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact rack_core big hu c up flip hz

end Tines
end VertexDecision.Universal.Fabric

