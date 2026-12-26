import VertexDecision.UniversalMeasureStation

noncomputable section
namespace VertexDecision.Universal.Measure
open Flare Ten.End UniversalWrite
open Lock.Plate (hand)
open PhysicalHinge (Direct turn turn_view turn_direct shift shift_view shift_direct)
open Ten.World (Pose)
open Branches (Turn)
open Supply.Bank (input)
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option Elab.async false

variable {d δ t : ℝ} {u : ℤ} {x y o v w : V2} {up b : Bool}

open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read unit rate)
open Supply.Bank (climb)
open Brace (Job)
open scoped Classical
set_option synthInstance.maxSize 16384

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {L : ℚ} {h : 0 < u}
    {q : Pull} {a : Turn}

variable {j : Job Q} {i k : Part} {s t' : XY}

def Join (j : Job Q) (h : 0 < u) (i k : Part) (s t' : XY) :=
  (⟨j.pack h (piece i),j.pack h (piece k),s,t'⟩ : Pin _) ∈ (Wire.route u h Q).board.pins

theorem part_inj : Function.Injective piece := by
  rintro (_|_|⟨b,f⟩) (_|_|⟨c,g⟩) e <;> simp [piece] at *
  assumption

theorem pack (j : Job Q) {p : Pin SocketBlock.Piece}
    (e : p ∈ (SocketBlock.board (j.mark u h) (j.pos u)).pins) :
    p.map (j.pack h) ∈ (Wire.route u h Q).board.pins := by
  have m : p.map (Lattice.insertAt j.name) ∈ (Lattice.layoutData u h Q).pins :=
    List.mem_flatMap.mpr ⟨j.name,Lattice.jobs_all j.name,List.mem_map_of_mem e⟩
  exact (Wire.route u h Q).new.pins _ m

theorem base_pin (j : Job Q) (h : 0 < u) :
    Join j h (.face false true) .bar (j.pos u) 0 :=
  pack j (p:=SocketBlock.base (j.mark u h) (j.pos u)) (.head _)

theorem tip_pin (j : Job Q) (h : 0 < u) :
    Join j h .bar .top (j.mark u h).tip 0 :=
  pack j (p:=SocketBlock.tip (j.mark u h)) (.tail _ (.head _))

theorem parent_gap (i : Bar.Node) (b : Bool) : Bar.parent i ≠ .arm b 17 := by
  cases i with
  | arm g k =>
    rw [Bar.parent]
    split
    · nofun
    intro e
    have v := congrArg Fin.val (Bar.Node.arm.inj e).2
    change k.val-1 = 17 at v
    omega
  | _ => nofun

theorem joins (g : Join j h i k s t') :
    (i = .face false true ∧ k = .bar ∧ s = j.pos u ∧ t' = 0) ∨
    (i = .bar ∧ k = .top ∧ s = (j.mark u h).tip ∧ t' = 0) := by
  have inner : Brace.Inside (piece i) := by cases i <;> simp [piece,Brace.Inside]
  obtain ⟨p,hp,r⟩ := j.local_pin inner g (.inl rfl)
  obtain ⟨b,c,d,e⟩ := Pin.mk.inj r
  have l : piece i = p.src := j.pack_inj h b
  have w : piece k = p.dst := j.pack_inj h c
  rcases SocketBlock.classify _ _ hp with rfl|rfl|⟨up,z,_,rfl⟩
  · exact .inl ⟨part_inj l,part_inj w,d,e⟩
  · exact .inr ⟨part_inj l,part_inj w,d,e⟩
  cases i with
  | bar | top => contradiction
  | face _ f => exact (parent_gap z f (SocketBlock.Piece.rack.inj l).2.symm).elim

end VertexDecision.Universal.Measure
