import VertexDecision.UniversalFabricIndexed

noncomputable section
namespace VertexDecision.Universal.Stamp
open Flare Trace Trace.Build Tilt Fabric
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {u : ℤ} {xs : List XY} {p q : Pt}

def Ordered (d : Packet u xs) := xs.take 2 =
  [d.move + control u d.p d.q false,d.move + control u d.p d.q true]

theorem grid_order (u : ℤ) (e : step p q) : Ordered (Fabric.grid u e) := by
  change (Trunk.link u p q).take 2 = [0 + Trunk.post u p q,0 + Trunk.post u q p]
  rw [zero_add,zero_add]
  rfl

set_option maxHeartbeats 2300000 in
theorem socket_order_local (up : Bool) (i : Bar.Node) (h : Decor.short i = true) :
    ((SocketBlock.corners up i).map (localAt up i)).take 2 =
    (Trunk.link 1 0 (course up i)).take 2 := by
  cases i with
  | stem | fork => contradiction
  | inlet => cases up <;> decide
  | arm b j =>
    fin_cases j
    all_goals try contradiction
    all_goals cases up <;> cases b <;> decide

theorem socket_order (up : Bool) (i : Bar.Node) (h : Decor.short i = true)
    (u : ℤ) (z : XY) : Ordered (socket up i h u z) := by
  let v := z + enlarge u (originAt up i)
  have k := congrArg (List.map (fun x => v + enlarge u x)) (socket_order_local up i h)
  rw [List.map_take,List.map_take,List.map_map] at k
  have a : (fun x => v + enlarge u x) ∘ localAt up i = Bar.point (Bar.scale (u^4)) z :=
    funext fun x => (transport up i u z x).symm
  rw [a,show (fun x => v + enlarge u x) = (v + ·) ∘ enlarge u by rfl,← List.map_map,
    Fabric.stretch] at k
  exact k

variable {m n : ℕ} {Q : Fin m → Equation (Fin n)} {hu : 0 < u}

theorem frame_order (i : Wire.Frame u hu Q) (h : Decor.connector i = true) :
    Ordered (frame i h) := by
  rcases i with (g|e)|⟨s,_|_⟩|l
  · contradiction
  · exact grid_order u (Trunk.walk_one e)
  · exact grid_order u (Wire.edge s)
  · contradiction
  exact grid_order u (Wire.finish l)

theorem local_order (hu : 0 < u) (z : Slot) (i : Fin 8) (t : Device) (j : Lattice.Pieces t)
    (h : Decor.part t j = true) : Ordered (localPacket hu z i t j h) := by
  cases t with
  | check | hinge => contradiction
  | bar b =>
    change SocketBlock.Piece at j
    cases j with
    | rack up k => exact socket_order up k h u (SocketBlock.center (Bar.scale (u^4))
        (Lattice.focus u z i - Lattice.grid u (0,50)) up)
    | stick | cap => contradiction

theorem ordered (i : Wire.Sheet u hu Q) (h : Decor.active i = true) :
    Ordered (packet i h) := by
  rcases i with i|⟨p,j⟩
  · exact frame_order i h
  exact local_order hu p.val.port.slot p.val.port.num p.val.dev j h

end VertexDecision.Universal.Stamp
