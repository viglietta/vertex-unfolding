import VertexDecision.UniversalFabricBar

noncomputable section
namespace VertexDecision.Universal.Fabric
open Flare Trace Build Cap Ten Ten.World Ten.Connector
open VertexDecision.Universal.Lattice (read unit)
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option Elab.async false

open Wire (Sheet Frame)
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Pieces station)

variable {F : Type} {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {hu : 0 < u}

def frame (i : Frame u hu Q) (h : Decor.connector i = true) :
    Packet u ((Wire.frame u hu Q).corners i) := by
  rcases i with (g|e)|⟨s,_|_⟩|l
  · contradiction
  · exact grid u (Trunk.walk_one e)
  · exact grid u (Wire.edge s)
  · contradiction
  exact grid u (Wire.finish l)

def localPacket (hu : 0 < u) (z : Slot) (i : Fin 8) (t : Device) (j : Pieces t)
    (h : Decor.part t j = true) : Packet u ((station u hu z i t).data.corners j) := by
  cases t with
  | check | hinge => contradiction
  | bar b =>
    change SocketBlock.Piece at j
    cases j with
    | rack up k => exact socket up k h u (SocketBlock.center (Bar.scale (u^4))
        (Lattice.focus u z i - Lattice.grid u (0,50)) up)
    | stick | cap => contradiction

def packet (i : Sheet u hu Q) (h : Decor.active i = true) :
    Packet u ((Wire.route u hu Q).board.corners i) := by
  rcases i with i|⟨p,j⟩
  · exact frame i h
  exact localPacket hu p.val.port.slot p.val.port.num p.val.dev j h

def Primary (D : Board F) (active : F → Bool) (p : Pin F) :=
  (active p.src = true → p.left ∈ (D.corners p.src).take 2) ∧
  (active p.dst = true → p.right ∈ (D.corners p.dst).take 2)

theorem frame_pins {p : Pin (Frame u hu Q)} (h : p ∈ (Wire.frame u hu Q).pins) :
    Primary (Wire.frame u hu Q) Decor.connector p := by
  rcases List.mem_append.mp h with a|b
  · obtain ⟨q,j,rfl⟩ := List.mem_map.mp a
    obtain ⟨⟨e,_|_⟩,_,rfl⟩ := List.mem_map.mp j
    · exact ⟨by nofun,fun _ => .head _⟩
    exact ⟨fun _ => .tail _ (.head _),by nofun⟩
  obtain ⟨⟨t,_|_⟩|l,_,rfl⟩ := List.mem_map.mp b
  · refine ⟨?_,fun _ => .head _⟩
    change Decor.connector (Wire.support u hu t) = true → _
    rw [Wire.support]
    split <;> nofun
  · exact ⟨fun _ => .tail _ (.head _),by nofun⟩
  exact ⟨by nofun,fun _ => .head _⟩

theorem socket_pins {s : ℤ} {k : ℝ} (r : Bar.Mark s k) (z : XY)
    {p : Pin SocketBlock.Piece} (h : p ∈ (SocketBlock.board r z).pins) :
    Primary (SocketBlock.board r z) Decor.socketLink p := by
  rcases SocketBlock.classify r z h with rfl|rfl|⟨up,i,h,rfl⟩
  · exact ⟨by nofun,by nofun⟩
  · exact ⟨by nofun,by nofun⟩
  have g : (Decor.short (Bar.parent i) = true →
      SocketBlock.post up i ∈ (SocketBlock.corners up (Bar.parent i)).take 2) ∧
      (Decor.short i = true → SocketBlock.post up i ∈ (SocketBlock.corners up i).take 2) := by
    cases i with
    | stem => contradiction
    | arm b j => cases up <;> cases b <;> fin_cases j <;> decide
    | _ => cases up <;> decide
  constructor <;> intro e <;> simp only [SocketBlock.board,SocketBlock.seam,← List.map_take]
  · exact List.mem_map_of_mem (g.1 e)
  exact List.mem_map_of_mem (g.2 e)

theorem local_pins (hu : 0 < u) (z : Slot) (i : Fin 8) (t : Device)
    (p : Pin (Pieces t)) (h : p ∈ (station u hu z i t).data.pins) :
    Primary (station u hu z i t).data (Decor.part t) p := by
  cases t with
  | check | hinge => exact ⟨by nofun,by nofun⟩
  | bar b =>
    exact socket_pins (Bar.rhombus (if b then 10000000 else 0) (u^4) (by positivity))
      (Lattice.focus u z i - Lattice.grid u (0,50)) h

theorem primary {p : Pin (Sheet u hu Q)} (h : p ∈ (Wire.route u hu Q).board.pins) :
    Primary (Wire.route u hu Q).board Decor.active p := by
  rcases List.mem_append.mp h with a|b
  · rcases List.mem_append.mp a with f|g
    · obtain ⟨q,k,rfl⟩ := List.mem_map.mp f
      exact frame_pins k
    obtain ⟨q,k,rfl⟩ := List.mem_map.mp g
    obtain ⟨j,_,l⟩ := List.mem_flatMap.mp k
    obtain ⟨p,w,rfl⟩ := List.mem_map.mp l
    exact local_pins hu j.val.port.slot j.val.port.num j.val.dev p w
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp b
  exact ⟨fun _ => .tail _ (.head _),fun e => (Bool.false_ne_true ((Decor.end_off l).symm.trans e)).elim⟩

theorem picked_slot {i : Sheet u hu Q} (a : Decor.active i = true) {x : XY}
    (s : (i,x) ∈ Exclusive.slots (Wire.route u hu Q).board.pins) :
    x ∈ ((Wire.route u hu Q).board.corners i).take 2 := by
  obtain ⟨p,hp,k⟩ := Exclusive.slot_iff.mp s
  rcases k with k|k <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
  · exact (primary hp).1 a
  exact (primary hp).2 a

end VertexDecision.Universal.Fabric

