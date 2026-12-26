import VertexDecision.UniversalYardJoins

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

theorem internal (ok : Agrees g) (p : Address Q) (t : ¬ Device.supported p)
    (k : Pin (Lattice.StationPart p)) (w : k ∈ localPins h p) :
    charge big (stations h Q large big) g (k.map (atJob h p)) ∧
    (menu big (stations h Q large big) g).accepts (atJob h p k.dst) k.right := by
  rcases p with ⟨⟨⟨z,i,v⟩,d,f,l⟩,r⟩
  change v = true at r
  subst v
  change z.used (n+3*m) at f
  change Build.code Q z i = some d at l
  cases d with
  | hinge => exact (t (.inl rfl)).elim
  | check q => exact (t (.inr ⟨q,rfl⟩)).elim
  | bar long => exact joins ok ⟨z,i,long,f,l⟩ k w

theorem landing (ok : Agrees g) (a : Brace.Job Q) (up : Bool) :
    let s := stations h Q large big
    Broad (item big s g (a.tile h up .stem))
      (origin big s (a.tile h up .stem) ((route u h Q).site (a.lead h up))) ∧
    (menu big s g).accepts (a.tile h up .stem) ((route u h Q).site (a.lead h up)) := by
  rw [a.landing]
  have t := covered ok a (.rack up .stem) rfl
  exact ⟨⟨t.1,t.2.1⟩,t.2.2.1⟩

theorem ports (ok : Agrees g) (l : LeadsOf u h Q) (t : ¬ Device.supported l.1) :
    Broad (item big (stations h Q large big) g (.inr (Lattice.endpiece l)))
      (origin big (stations h Q large big) (.inr (Lattice.endpiece l)) ((route u h Q).site l)) ∧
    (menu big (stations h Q large big) g).accepts (.inr (Lattice.endpiece l)) ((route u h Q).site l) := by
  rcases l with ⟨⟨⟨⟨z,i,v⟩,d,f,l⟩,r⟩,w⟩
  change v = true at r
  subst v
  change z.used (n+3*m) at f
  change Build.code Q z i = some d at l
  cases d with
  | hinge => exact (t (.inl rfl)).elim
  | check q => exact (t (.inr ⟨q,rfl⟩)).elim
  | bar long =>
    let a : Brace.Job Q := ⟨z,i,long,f,l⟩
    rcases w with j|j
    · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
      exact landing ok a false
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    exact landing ok a true

abbrev Supported (h : 0 < u) (Q : Fin m → Equation (Fin n)) (large : 10^9 ≤ u) (big : 40000 ≤ L) :=
  ∀ j : Lattice.Parts Q, Device.supported j.1 →
    ∀ e, Profile ((stations h Q large big).rest j e).rim

def combine (f : Supported h Q large big) : Profiles (stations h Q large big) :=
  fun j e => if t : Device.supported j.1 then f j t e else profile h large big j t e

theorem combine_agrees (f : Supported h Q large big) : Agrees (combine f) := by
  intro j t e
  rw [combine,dite_eq_right t]

theorem combine_on (f : Supported h Q large big) (j : Lattice.Parts Q)
    (t : Device.supported j.1) (e : Decor.active (.inr j : Sheet u h Q) = false) :
    combine f j e = f j t e := by rw [combine,dite_eq_left t]

theorem works (ok : Agrees g)
    (heads : ∀ l : LeadsOf u h Q, Device.supported l.1 →
      Broad (item big (stations h Q large big) g (.inr (Lattice.endpiece l)))
        (origin big (stations h Q large big) (.inr (Lattice.endpiece l)) ((route u h Q).site l)) ∧
      (menu big (stations h Q large big) g).accepts (.inr (Lattice.endpiece l)) ((route u h Q).site l))
    (pins : ∀ p : Address Q, Device.supported p → ∀ k ∈ localPins h p,
      charge big (stations h Q large big) g (k.map (atJob h p)) ∧
      (menu big (stations h Q large big) g).accepts (atJob h p k.dst) k.right) :
    Fabric.Wide.Works big (stations h Q large big) g :=
  ⟨fun l => (em _).elim (heads l) (ports ok l),
    fun p => (em _).elim (pins p) (internal ok p)⟩

end VertexDecision.Universal.Yard

