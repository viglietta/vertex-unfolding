import VertexDecision.UniversalBeamHat
import VertexDecision.UniversalBraceAll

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

def part (b : Bool) : Piece := if b then .cap else .stick

theorem internal (b : Bool) : Inside (part b) := by cases b <;> simp [part,Brace.Inside]

variable (a : Job Q)

theorem marked (h : 0 < u) (b : Bool) {x : XY}
    (g : (a.pack h (part b),x) ∈ Exclusive.slots (route u h Q).board.pins) :
    x ∈ (route u h Q).board.corners (a.pack h (part b)) := by
  obtain ⟨v,t,q⟩ := a.local_slot (internal b) g
  have p := SocketBlock.marked _ _ v t
  change x ∈ (SocketBlock.board (a.mark u h) (a.pos u)).corners (part b)
  rcases q with ⟨l,rfl⟩|⟨l,rfl⟩
  · rw [← l]; exact p.1
  rw [← l]; exact p.2

theorem passive (h : 0 < u) (b : Bool) {x : XY} {k : Sheet u h Q}
    (g : Regular.paired (a.pack h (part b)) k x) (act : Decor.active k = true) : False := by
  obtain ⟨v,t,q⟩ := a.local_touch (internal b) g
  rcases SocketBlock.classify _ _ t with rfl|rfl|⟨up,i,_,rfl⟩
  · rcases q with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> contradiction
  · rcases q with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> contradiction
  rcases q with ⟨q,_⟩|⟨q,_⟩ <;> cases b <;> cases q

def boundaryOf (a : Job Q) (u : ℤ) (d δ : ℝ) (b : Bool) :=
  if b then hat d δ else body (input u a.long)

theorem retained (h : 0 < u) (d δ : ℝ) (b : Bool) (x : XY)
    (g : x ∈ (route u h Q).board.corners (a.pack h (part b))) :
    atCorner 0 (unit u)⁻¹ x ∈ Lock.Plate.corners (boundaryOf a u d δ b) := by
  rw [atCorner,zero_add]
  cases b
  · exact keep h a.long g
  exact hat_keep h d δ g

def plate (h : 0 < u) (r : Range d δ) (b : Bool) :
    Fabric.Outline (route u h Q).board u (a.pack h (part b)) where
  rim := boundaryOf a u d δ b
  origin := 0
  rich := by
    cases b
    · exact boundary (input u a.long) (by norm_num [input])
    exact top r
  zero := by
    cases b
    · exact (point (input u a.long)).1
    exact (hat_pins d δ).1
  bound := by cases b <;> simp [boundaryOf,bounds,hat_size]
  core x g := subset_convexHull _ _ (retained a h _ _ b x g)
  prior x g := retained a h _ _ b x (marked a h b g)

theorem fit (sense : Sheet u h Q → Bool) (L : ℚ) (r : Range d δ) (b : Bool) :
    Regular.fitsAt sense L (a.pack h (part b)) (plate a h r b) :=
  fun _ _ g z => (passive a h b g z).elim

theorem bar (big : 40000 ≤ L) (r : Range (1/(L:ℝ)) δ) (tiny : δ ≤ 1/10000000000)
    (base : Sheet u h Q → Bool) (z : Piece) (p : Decor.socketLink z = false) :
    ∃ T, Regular.fitsAt (Brace.preset base) L (a.pack h z) T :=
  a.complete big r tiny (a.ready base) ⟨_,fit a _ L r false⟩ ⟨_,fit a _ L r true⟩ z p

end VertexDecision.Universal.Beam
