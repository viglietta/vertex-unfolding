import VertexDecision.UniversalGarageOrbit

noncomputable section
namespace VertexDecision.Universal.Garage
open Flare Trace.Build UniversalWrite
open Trace (Slot focus)
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (read unit rate LeadsOf endpiece)
open Brace (Job)
open Bar (Node)
open SocketBlock (Piece)
open Wire (Sheet route)
open Distance (Box Bounded near_iff)
open Ten.Opening (Allowed)
open Ten.World (Pose)
open Branches (Turn)
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {up b f k : Bool} {D : Design Q (rate u)} {j : Job Q} {L : ℚ}
    {large : 10^9 ≤ u} {big : 40000 ≤ L} {i r : Node} {x y c : V2}
    {A B : Set V2} {a : ℕ → Turn} {N w : ℕ} {δ : ℝ}

open Measure (Part addAt startAt liftAt piece rims common)
open Lock.Plate (hand)
variable {p q : Piece}

inductive Equipment (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) : Piece → Bool → Set V2 → Prop
  | rack {up : Bool} {i : Node} {b : Bool} {A : Set V2} (g : Rack h large big D j up i b A) :
      Equipment h large big D j (.rack up i) b A
  | stick : Equipment h large big D j .stick true (core D j L .bar)
  | cap : Equipment h large big D j .cap true (core D j L .top)

def board (h : 0 < u) (j : Job Q) := SocketBlock.board (j.mark u h) (j.pos u)

theorem Equipment.window (s : Equipment h large big D j p b A) (sm : Bounded D (1/100)) :
    District.Window D h large big ⟨j.name,p⟩ A := by
  cases s with
  | rack g => exact g.window sm
  | stick =>
    exact Garage.window h large big sm (fun _ e => (narrow_stick h large e).room _)
      (fun _ => by nofun)
  | cap =>
    exact Garage.window h large big sm (fun _ e => (narrow_cap h large big e).room _)
      (fun _ => by nofun)

theorem Equipment.racked (s : Equipment h large big D j (.rack up i) b A) :
    Rack h large big D j up i b A := by
  cases s with
  | rack t => exact t

theorem Equipment.mid {v : Part} (s : Equipment h large big D j (piece v) b A) :
    b = true ∧ A = core D j L v := by
  cases v with
  | bar | top => cases s; exact ⟨rfl,rfl⟩
  | face up f => exact s.racked.face

theorem Equipment.base (s : Equipment h large big D j (.rack false (.arm true 17)) true A)
    (t : Equipment h large big D j .stick true B) :
    convexHull ℝ A ∩ convexHull ℝ B = {startAt D j} := by
  rw [s.racked.face.2,(Equipment.mid (v:=.bar) t).2]
  exact lower_pin h large big D j

theorem Equipment.tip (s : Equipment h large big D j .stick true A)
    (t : Equipment h large big D j .cap true B) :
    convexHull ℝ A ∩ convexHull ℝ B = {startAt D j + liftAt D j} := by
  rw [(Equipment.mid (v:=.bar) s).2,(Equipment.mid (v:=.top) t).2]
  exact upper_pin h large big D j

def contact (D : Design Q (rate u)) (j : Job Q) : Piece → V2
  | .stick => startAt D j
  | .cap => startAt D j + liftAt D j
  | .rack up i => Drive.mark D j up i

theorem Equipment.joint (z : Pin Piece) (e : z ∈ (board h j).pins)
    (s : Equipment h large big D j z.src true A)
    (t : Equipment h large big D j z.dst true B) :
    convexHull ℝ A ∩ convexHull ℝ B = {contact D j z.dst} := by
  rcases SocketBlock.classify _ _ e with rfl|rfl|⟨up,i,v,rfl⟩
  · exact s.base t
  · exact s.tip t
  rw [Set.inter_comm]
  exact t.racked.join s.racked v

theorem Rack.clean (s : Rack h large big D j up i b A)
    (t : Rack h large big D j up r f B) (ne : i ≠ r)
    (free : b = true → f = true → ¬ (board h j).adj (.rack up i) (.rack up r)) :
    Clear (Drive.stage h D j up i) (Drive.stage h D j up r) A B := by
  by_cases m : front i ∧ front r
  · obtain ⟨l,w⟩ := m
    obtain ⟨b',rfl⟩ : ∃ b', i = .arm b' 17 :=
      l.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
    obtain ⟨f',rfl⟩ : ∃ f', r = .arm f' 17 :=
      w.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
    rw [s.face.2,t.face.2]
    exact jaws_clear h large big D j up b' f' (fun e => ne (by rw [e]))
  left
  apply Set.disjoint_left.mpr
  intro x l r
  obtain ⟨p,q,v⟩ := (s.touch (x:=x) t ne m).mp ⟨l,r⟩
  apply free p q
  rcases v with ⟨v,rfl,_⟩|⟨v,rfl,_⟩
  · exact ⟨_,SocketBlock.list_seam _ _ up _ v,.inr ⟨rfl,rfl⟩⟩
  exact ⟨_,SocketBlock.list_seam _ _ up _ v,.inl ⟨rfl,rfl⟩⟩

end VertexDecision.Universal.Garage

