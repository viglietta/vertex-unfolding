import VertexDecision.UniversalBraceArrange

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

def Inside (p : SocketBlock.Piece) := p ≠ .rack false .stem ∧ p ≠ .rack true .stem

namespace Job
variable (a : Job Q) {k : Sheet u h Q}

theorem local_pin {p : Pin (Sheet u h Q)} {z : SocketBlock.Piece} (j : Inside z)
    (hp : p ∈ (route u h Q).board.pins) (t : p.src = a.pack h z ∨ p.dst = a.pack h z) :
    ∃ v ∈ (SocketBlock.board (a.mark u h) (a.pos u)).pins, p = v.map (a.pack h) := by
  rcases List.mem_append.mp hp with r|r
  · rcases List.mem_append.mp r with f|g
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp f
      rcases t with t|t <;> cases t
    obtain ⟨p,l,rfl⟩ := List.mem_map.mp g
    obtain ⟨b,_,v⟩ := List.mem_flatMap.mp l
    obtain ⟨q,s,rfl⟩ := List.mem_map.mp v
    obtain rfl : b = a.name := by
      rcases t with t|t <;> exact congrArg Sigma.fst (Sum.inr.inj t)
    exact ⟨q,s,rfl⟩
  obtain ⟨⟨b,w⟩,_,rfl⟩ := List.mem_map.mp r
  rcases t with t|t
  · cases t
  obtain rfl : b = a.name := congrArg Sigma.fst (Sum.inr.inj t)
  rcases w with i|i
  · have e : i = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    subst i
    exact (j.1 (a.pack_inj h (show a.pack h (.rack false .stem) = a.pack h z from t)).symm).elim
  have e : i = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
  subst i
  exact (j.2 (a.pack_inj h (show a.pack h (.rack true .stem) = a.pack h z from t)).symm).elim

theorem local_slot {z : SocketBlock.Piece} (j : Inside z)
    (t : (a.pack h z,x) ∈ Exclusive.slots (route u h Q).board.pins) :
    ∃ v ∈ (SocketBlock.board (a.mark u h) (a.pos u)).pins,
      (v.src = z ∧ v.left = x) ∨ (v.dst = z ∧ v.right = x) := by
  obtain ⟨p,hp,r⟩ := Exclusive.slot_iff.mp t
  obtain ⟨v,hv,rfl⟩ := a.local_pin j hp
    (r.imp (fun g => (Prod.mk.inj g).1.symm) (fun g => (Prod.mk.inj g).1.symm))
  exact ⟨v,hv,r.imp
    (fun g => ⟨a.pack_inj h (Prod.mk.inj g).1.symm,(Prod.mk.inj g).2.symm⟩)
    (fun g => ⟨a.pack_inj h (Prod.mk.inj g).1.symm,(Prod.mk.inj g).2.symm⟩)⟩

theorem local_touch {z : SocketBlock.Piece} (j : Inside z) (t : Regular.paired (a.pack h z) k x) :
    ∃ v ∈ (SocketBlock.board (a.mark u h) (a.pos u)).pins,
      (v.src = z ∧ a.pack h v.dst = k ∧ v.left = x) ∨
      (v.dst = z ∧ a.pack h v.src = k ∧ v.right = x) := by
  rcases t with t|t
  · obtain ⟨v,hv,r⟩ := a.local_pin j t (.inl rfl)
    refine ⟨v,hv,.inl ⟨a.pack_inj h (congrArg Pin.src r.symm),congrArg Pin.dst r.symm,
      congrArg Pin.left r.symm⟩⟩
  obtain ⟨v,hv,r⟩ := a.local_pin j t (.inr rfl)
  exact ⟨v,hv,.inr ⟨a.pack_inj h (congrArg Pin.dst r.symm),congrArg Pin.src r.symm,
    congrArg Pin.right r.symm⟩⟩

theorem jaw_arrival {b : Bool} (t : Regular.paired (a.tile h up (.arm b 17)) k x)
    (act : Decor.active k = true) :
    k = a.tile h up (.arm b 16) ∧ x = a.pin u up (.arm b 17) := by
  obtain ⟨v,hv,w⟩ := a.local_touch (z:=.rack up (.arm b 17)) (by unfold Inside; simp) t
  rcases SocketBlock.classify _ _ hv with rfl|rfl|⟨v,i,_,rfl⟩
  · rcases w with ⟨_,rfl,_⟩|⟨e,_⟩
    · contradiction
    cases e
  · rcases w with ⟨e,_⟩|⟨e,_⟩ <;> cases e
  simp only [SocketBlock.seam,SocketBlock.Piece.rack.injEq] at w
  rcases w with ⟨⟨_,z⟩,_⟩|⟨⟨rfl,rfl⟩,rfl,rfl⟩
  · cases i with
    | arm s l =>
      rw [Bar.parent] at z
      split at z
      · contradiction
      have e := congrArg Fin.val (Bar.Node.arm.inj z).2
      change l.val-1 = 17 at e
      omega
    | _ => contradiction
  exact ⟨rfl,rfl⟩

end Job

end VertexDecision.Universal.Brace

