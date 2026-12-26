import VertexDecision.UniversalYardGood

noncomputable section
namespace VertexDecision.Universal.Yard
open Flare Trace Trace.Build Tilt
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (unit rate Parts Address LeadsOf)
open Fabric.Wide (Profiles)
open Travel (Profile Broad)
open SocketBlock (Piece)
open Wire (Sheet route)
open TileTime (stations)
open Ten.End (Range)
open scoped Classical
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 6000
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {L : ℚ} {d δ : ℝ} {a : Brace.Job Q} {up b : Bool} {i j : Bar.Node} {x : XY}

open Fabric.Wide (item origin menu charge atJob localPins)
variable {large : 10^9 ≤ u} {big : 40000 ≤ L}
    {g : Profiles (stations h Q large big)}

def Join (g : Profiles (stations h Q large big)) (a : Brace.Job Q) (k : Pin Piece) :=
  charge big (stations h Q large big) g (k.map (a.pack h)) ∧
  (menu big (stations h Q large big) g).accepts (a.pack h k.dst) k.right

theorem base (ok : Agrees g) (a : Brace.Job Q) :
    Join g a (SocketBlock.base (a.mark u h) (a.pos u)) := by
  have j := covered ok a (.rack false (.arm true 17)) rfl
  have r := covered ok a .stick rfl
  exact ⟨⟨(j.2.2.2.2 rfl rfl).trans_eq r.1.symm,r.2.1.trans j.1⟩,r.2.2.2⟩

theorem tip (ok : Agrees g) (a : Brace.Job Q) :
    Join g a (SocketBlock.tip (a.mark u h)) := by
  have r := covered ok a .stick rfl
  have c := covered ok a .cap rfl
  exact ⟨⟨r.2.2.1.trans c.1,c.2.1.trans_eq r.1.symm⟩,c.2.2⟩

theorem seam (ok : Agrees g) (a : Brace.Job Q) (up : Bool) (i : Bar.Node)
    (t : i ≠ .stem) :
    Join g a (SocketBlock.seam (Bar.scale (u^4)) (a.pos u) up i) := by
  let k := SocketBlock.seam (Bar.scale (u^4)) (a.pos u) up i
  have r : k ∈ localPins h a.name := SocketBlock.list_seam (a.mark u h) (a.pos u) up i t
  have b := ((route u h Q).embed a.name).link k r
  have src : (a.tile h up (Bar.parent i),a.pin u up i) ∈ Exclusive.slots (route u h Q).board.pins :=
    Exclusive.slot_iff.mpr ⟨_,b,.inl rfl⟩
  have dst : (a.tile h up i,a.pin u up i) ∈ Exclusive.slots (route u h Q).board.pins :=
    Exclusive.slot_iff.mpr ⟨_,b,.inr rfl⟩
  have f := front ok a up i t src
  have d := rear ok a up i dst
  exact ⟨f.join d.1,d.2⟩

theorem joins (ok : Agrees g) (a : Brace.Job Q) (k : Pin Piece)
    (w : k ∈ localPins h a.name) : Join g a k := by
  rcases SocketBlock.classify (a.mark u h) (a.pos u) w with rfl|rfl|⟨p,i,t,rfl⟩
  · exact base ok a
  · exact tip ok a
  exact seam ok a p i t

end VertexDecision.Universal.Yard

