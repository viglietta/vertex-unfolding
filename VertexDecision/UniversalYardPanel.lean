import VertexDecision.UniversalYardEnds
import VertexDecision.UniversalYardRacks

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

theorem socket (h : 0 < u) (a : Brace.Job Q) (large : 10^9 ≤ u)
    (big : 40000 ≤ L) (z : Piece) (e : Decor.socketLink z = false) :
    Obtain a h z (Beam.socket (h:=h) large big a z e).val := by
  have r := Device.range large big
  have t := Beam.tiny large
  cases z with
  | stick => exact beam h a large r
  | cap => exact cap h a large r
  | rack up i =>
    change Decor.short i = false at e
    by_cases q : i = .arm false 17
    · subst i
      exact jaw h a r t up false
    by_cases w : i = .arm true 17
    · subst i
      exact jaw h a r t up true
    by_cases j : i = .fork
    · subst i
      exact fork h a big up (!Beam.finalSense (a.tile h up .inlet))
    have g : Brace.Plain i := (Brace.Job.kind e (by rintro (_|_) <;> assumption)).resolve_right j
    simp only [Beam.socket,q,w,j,dite_false]
    exact ordinary h a big Beam.finalSense up g

theorem station (h : 0 < u) (a : Brace.Job Q) (large : 10^9 ≤ u)
    (big : 40000 ≤ L) (z : Piece) (e : Decor.socketLink z = false) :
    Obtain a h z ((stations h Q large big).rest ⟨a.name,z⟩ e) := by
  change Obtain a h z (Beam.partAt (h:=h) large big ⟨a.name,z⟩ e).val
  erw [Beam.partAt,dite_eq_right (no_bar a)]
  exact socket h a large big z e

def profile (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (j : Lattice.Parts Q)
    (t : ¬ Device.supported j.1)
    (e : Decor.active (.inr j : Sheet u h Q) = false) :
    Profile ((stations h Q large big).rest j e).rim := by
  rcases j with ⟨⟨⟨⟨z,i,v⟩,d,f,g⟩,r⟩,w⟩
  change v = true at r
  subst v
  change z.used (n+3*m) at f
  change Build.code Q z i = some d at g
  cases d with
  | hinge => exact (t (.inl rfl)).elim
  | check k => exact (t (.inr ⟨k,rfl⟩)).elim
  | bar long => exact (station h (Q:=Q) ⟨z,i,long,f,g⟩ large big w e).choose

variable {large : 10^9 ≤ u} {big : 40000 ≤ L}

def Agrees (g : Profiles (stations h Q large big)) :=
  ∀ j : Lattice.Parts Q, ∀ t e, g j e = profile h large big j t e

theorem agreed {g : Profiles (stations h Q large big)} (ok : Agrees g)
    (a : Brace.Job Q) (z : Piece) (e : Decor.socketLink z = false) :
    Good a h z ((stations h Q large big).rest ⟨a.name,z⟩ e).origin (g ⟨a.name,z⟩ e) := by
  erw [ok ⟨a.name,z⟩ (no_bar a) e]
  exact (station h a large big z e).choose_spec

end VertexDecision.Universal.Yard

