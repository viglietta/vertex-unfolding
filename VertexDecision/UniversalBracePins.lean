import VertexDecision.UniversalBraceJob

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

def Touch {F : Type} (p : Pin F) (i k : F) (x : XY) :=
  (p.src = i ∧ p.dst = k ∧ p.left = x) ∨ (p.dst = i ∧ p.src = k ∧ p.right = x)

namespace Job
variable (a : Job Q) {k : Sheet u h Q}

theorem internal {p : Pin SocketBlock.Piece} (t : Minor i)
    (hp : p ∈ (SocketBlock.board (a.mark u h) (a.pos u)).pins)
    (d : Touch (p.map (a.pack h)) (a.tile h up i) k x) : a.Adjacent h up i k x := by
  have tr : (p.src = .rack up i ∧ a.pack h p.dst = k ∧ p.left = x) ∨
      (p.dst = .rack up i ∧ a.pack h p.src = k ∧ p.right = x) :=
    d.imp (fun z => ⟨a.pack_inj h z.1,z.2⟩) (fun z => ⟨a.pack_inj h z.1,z.2⟩)
  rcases SocketBlock.classify _ _ hp with rfl|rfl|⟨w,j,g,rfl⟩
  · rcases tr with ⟨e,_⟩|⟨e,_⟩
    · exact (t (SocketBlock.Piece.rack.inj e).2.symm).elim
    cases e
  · rcases tr with ⟨e,_⟩|⟨e,_⟩ <;> cases e
  simp only [SocketBlock.seam,SocketBlock.Piece.rack.injEq] at tr
  rcases tr with ⟨⟨rfl,rfl⟩,rfl,rfl⟩|⟨⟨rfl,rfl⟩,rfl,rfl⟩
  · exact .inr ⟨j,g,rfl,rfl,rfl⟩
  exact .inl ⟨by rw [incoming,ite_eq_right g]; rfl,rfl⟩

theorem lead_end {l : Lattice.LeadsOf u h Q}
    (z : (.inr (Lattice.endpiece l) : Sheet u h Q) = a.tile h up i) :
    l = a.lead h up ∧ i = .stem := by
  obtain ⟨b,r⟩ := l
  obtain rfl : b = a.name := congrArg Sigma.fst (Sum.inr.inj z)
  rcases r with j|j
  · have e : j = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    subst j
    obtain ⟨rfl,rfl⟩ := SocketBlock.Piece.rack.inj (a.pack_inj h
      (show a.pack h (.rack false .stem) = a.pack h (.rack up i) from z))
    exact ⟨rfl,rfl⟩
  have e : j = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
  subst j
  obtain ⟨rfl,rfl⟩ := SocketBlock.Piece.rack.inj (a.pack_inj h
    (show a.pack h (.rack true .stem) = a.pack h (.rack up i) from z))
  exact ⟨rfl,rfl⟩

theorem touch {p : Pin (Sheet u h Q)} (t : Minor i)
    (hp : p ∈ (route u h Q).board.pins)
    (z : Touch p (a.tile h up i) k x) : a.Adjacent h up i k x := by
  rcases List.mem_append.mp hp with r|r
  · rcases List.mem_append.mp r with f|g
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp f
      rcases z with ⟨z,_⟩|⟨z,_⟩ <;> cases z
    obtain ⟨p,l,rfl⟩ := List.mem_map.mp g
    obtain ⟨b,_,v⟩ := List.mem_flatMap.mp l
    obtain ⟨q,s,rfl⟩ := List.mem_map.mp v
    obtain rfl : b = a.name := by
      rcases z with ⟨z,_⟩|⟨z,_⟩ <;> exact congrArg Sigma.fst (Sum.inr.inj z)
    exact a.internal (p:=q) t s z
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp r
  rcases z with ⟨z,_⟩|⟨g,rfl,rfl⟩
  · cases z
  obtain ⟨rfl,rfl⟩ := a.lead_end g
  exact .inl ⟨rfl,a.landing h up⟩

theorem arrives (t : Minor i) (z : Regular.paired (a.tile h up i) k x) :
    a.Adjacent h up i k x := by
  rcases z with z|z
  · exact a.touch t z (.inl ⟨rfl,rfl,rfl⟩)
  exact a.touch t z (.inr ⟨rfl,rfl,rfl⟩)

theorem old_slot (t : Minor i)
    (z : (a.tile h up i,x) ∈ Exclusive.slots (route u h Q).board.pins) :
    ∃ k, a.Adjacent h up i k x := by
  obtain ⟨p,hp,v⟩ := Exclusive.slot_iff.mp z
  rcases v with v|v
  · obtain ⟨d,rfl⟩ := Prod.mk.inj v
    exact ⟨_,a.touch t hp (.inl ⟨d.symm,rfl,rfl⟩)⟩
  obtain ⟨d,rfl⟩ := Prod.mk.inj v
  exact ⟨_,a.touch t hp (.inr ⟨d.symm,rfl,rfl⟩)⟩

end Job

end VertexDecision.Universal.Brace

