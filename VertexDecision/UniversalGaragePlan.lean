import VertexDecision.UniversalGarageEquipment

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

theorem Rack.stick (s : Rack h large big D j up i b A)
    (free : b = true → ¬ (board h j).adj (.rack up i) .stick) :
    Clear (Drive.stage h D j up i) .fixed A (core D j L .bar) := by
  by_cases z : front i
  · obtain ⟨f,rfl⟩ : ∃ f, i = .arm f 17 :=
      z.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
    rw [s.face.2]
    apply Clear.swap
    apply stick_pair h large big D j up f
    rintro rfl rfl
    exact free s.face.1 ⟨_,List.Mem.head _,.inl ⟨rfl,rfl⟩⟩
  exact .inl (Set.disjoint_left.mpr fun _ e v => (narrow_stick h large v).excludes z (s.inside e))

theorem Rack.cap (s : Rack h large big D j up i b A) :
    Clear (Drive.stage h D j up i) .fixed A (core D j L .top) := by
  by_cases z : front i
  · obtain ⟨f,rfl⟩ : ∃ f, i = .arm f 17 :=
      z.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)
    rw [s.face.2]
    exact Clear.swap (cap_pair h large big D j up f)
  exact .inl (Set.disjoint_left.mpr fun _ e v => (narrow_cap h large big v).excludes z (s.inside e))

theorem symmetric {h : 0 < u} (w : (board h j).adj p q) : (board h j).adj q p := by
  obtain ⟨v,e,z⟩ := w
  exact ⟨v,e,z.symm⟩

theorem Equipment.clear (s : Equipment h large big D j p b A)
    (t : Equipment h large big D j q f B) (ne : p ≠ q)
    (free : b = true → f = true → ¬ (board h j).adj p q) :
    Clear (Drive.drive h D j p) (Drive.drive h D j q) A B := by
  cases s with
  | @rack up i b A s =>
    cases t with
    | @rack up' r f B t =>
      by_cases z : up = up'
      · subst up'
        exact s.clean t (fun e => ne (by rw [e])) free
      obtain rfl : up' = !up := by cases up <;> cases up' <;> first | rfl | contradiction
      exact .inl (s.opposite t)
    | stick => exact s.stick (fun g => free g rfl)
    | cap => exact s.cap
  | stick =>
    cases t with
    | rack t => exact (t.stick (fun g w => free rfl g (symmetric w))).swap
    | stick => contradiction
    | cap => exact (free rfl rfl ⟨_,.tail _ (.head _),.inl ⟨rfl,rfl⟩⟩).elim
  | cap =>
    cases t with
    | rack t => exact t.cap.swap
    | stick => exact (free rfl rfl ⟨_,.tail _ (.head _),.inr ⟨rfl,rfl⟩⟩).elim
    | cap => contradiction

structure Plan (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (D : Design Q (rate u)) (j : Job Q) : Prop where
  windows : ∀ {p b A}, Equipment h large big D j p b A →
    District.Window D h large big ⟨j.name,p⟩ A
  joints : ∀ (z : Pin Piece), z ∈ (board h j).pins → ∀ {A B},
    Equipment h large big D j z.src true A → Equipment h large big D j z.dst true B →
    convexHull ℝ A ∩ convexHull ℝ B = {contact D j z.dst}
  free : ∀ {p q b f A B}, Equipment h large big D j p b A → Equipment h large big D j q f B →
    p ≠ q → (b = true → f = true → ¬ (board h j).adj p q) →
    Clear (Drive.drive h D j p) (Drive.drive h D j q) A B

theorem station (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L)
    (sm : Bounded D (1/100)) (j : Job Q) : Plan h large big D j :=
  ⟨fun s => s.window sm,fun z e {_ _} s t => Equipment.joint z e s t,fun s t => s.clear t⟩

end VertexDecision.Universal.Garage

