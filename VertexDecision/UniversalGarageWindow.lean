import VertexDecision.UniversalGarageSpace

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

open Trace (Pole Port)
open District (Window Facing cable)
variable {p : Piece}

theorem centers (h : 0 < u) (D : Design Q (rate u)) (j : Job Q) :
    center D j false = focus j.slot j.num + (0,-50) + D.pos j.slot.left ∧
    center D j true = focus j.slot j.num + (0,50) + D.pos j.slot.right := by
  simp only [center,Drive.offset,focus_eq h,Bool.false_eq_true,ite_false,ite_true]
  exact ⟨add_comm _ _,add_comm _ _⟩

theorem windward (h : 0 < u) (w : ∀ x ∈ convexHull ℝ A, Bounds D j p x) :
    Facing D ⟨j.name,p⟩ A := by
  intro a z i
  change a.port.slot = j.slot at z
  change a.port.num = j.num at i
  have b : a.kind = .bar := by
    have e := a.assigned
    rw [z,i,j.assigned] at e
    rw [Tap.kind,← Option.some.inj e]
    rfl
  have v := a.oriented
  rw [b] at v
  change poleAt a.port = if a.left then Pole.bottom else Pole.top at v
  rw [b,v]
  intro x hx
  have l := (w _ (subset_convexHull ℝ _ hx)).lo
  have r := (w _ (subset_convexHull ℝ _ hx)).hi
  rw [(centers h D j).1] at l
  rw [(centers h D j).2] at r
  rw [Port.owns,z,i,Tap.left]
  cases a.port.left <;> simp [Pole.unit,Lock.N,dot2] at l r ⊢ <;> linarith only [l,r]

theorem confined (h : 0 < u) (sm : Bounded D (1/100))
    (w : ∀ x ∈ convexHull ℝ A, Bounds D j p x) : Box (Distance.site j.name) 82 A := by
  obtain ⟨l,r⟩ := Trace.endpoints (s:=j.slot) (L:=n+3*m) j.used
  intro x hx
  have m := w _ (subset_convexHull ℝ _ hx)
  have tx := m.width
  have ty := m.lo
  have tz := m.hi
  have u := sm _ l
  have v := sm _ r
  change dist x (focus j.slot j.num) ≤ _
  rw [← near_iff]
  simp only [(centers h D j).1,(centers h D j).2,Prod.fst_add,Prod.snd_add,Prod.fst_sub,
    Prod.snd_sub,Slide.Near,abs_le] at tx ty tz u v ⊢
  repeat' first | apply And.intro | linarith only [u,v,tx,ty,tz]

theorem cable_eq (h : 0 < u) (j : Job Q) (up : Bool) :
    cable (j.lead h up) =
      focus j.slot j.num + (0,if up then 487/8 else -487/8) := by
  rw [cable,j.landing,Drive.pin_read h,focus_eq h]
  cases up <;> ext <;> norm_num [realPt,SocketBlock.post,Bar.joint,Bar.upside] <;> ring

theorem cable_far (h : 0 < u) (sm : Bounded D (1/100)) (w : Bounds D j p x)
    (e : p ≠ .rack up .stem) : 1/2 < dist x (cable (j.lead h up)) := by
  by_contra! g
  rw [cable_eq h j,← near_iff] at g
  have a := abs_le.mp g.2
  obtain ⟨l,r⟩ := Trace.endpoints (s:=j.slot) (L:=n+3*m) j.used
  cases up
  · have f := w.lower e
    have z := abs_le.mp (sm _ l).2
    rw [(centers h D j).1] at f
    simp at f a
    linarith only [f,a,z]
  have f := w.upper e
  have z := abs_le.mp (sm _ r).2
  rw [(centers h D j).2] at f
  simp at f a
  linarith only [f,a,z]

theorem window (h : 0 < u) (large : 10^9 ≤ u) (big : 40000 ≤ L) (sm : Bounded D (1/100))
    (w : ∀ x ∈ convexHull ℝ A, Bounds D j p x)
    (stem : ∀ up, p = .rack up .stem → A = Awning.placed D large big (j.lead h up)) :
    Window D h large big ⟨j.name,p⟩ A := by
  refine ⟨confined h sm w,windward h w,?_⟩
  rintro ⟨t,k⟩ same
  change t = j.name at same
  subst t
  obtain ⟨up,e⟩ : ∃ up, (⟨j.name,k⟩ : LeadsOf u h Q) = j.lead h up := by
    rcases k with l|l
    · obtain rfl : l = (0:Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
      exact ⟨false,rfl⟩
    obtain rfl : l = (0:Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    exact ⟨true,rfl⟩
  rw [e]
  have m : endpiece (j.lead h up) = ⟨j.name,.rack up .stem⟩ := by cases up <;> rfl
  rw [m]
  by_cases z : p = .rack up .stem
  · exact .inl ⟨by rw [z],stem up z⟩
  exact .inr ⟨fun eq => z (eq_of_heq (Sigma.mk.inj eq.symm).2),
    fun x hx => cable_far h sm (w x hx) z⟩

theorem Rack.stem (s : Rack h large big D j up .stem b A) :
    b = true ∧ A = Awning.placed D large big (j.lead h up) := by
  cases s with
  | passive p =>
    refine ⟨rfl,?_⟩
    have v : Awning.carry D (Wire.tail (j.lead h up)) = (Drive.offset D j up + ·) := by
      funext x
      rw [Awning.carry,add_comm]
      cases up <;> rfl
    rw [Awning.placed,v]
    cases up <;> rfl
  | _ => contradiction

theorem Rack.window (s : Rack h large big D j up i b A) (sm : Bounded D (1/100)) :
    Window D h large big ⟨j.name,.rack up i⟩ A := by
  refine Garage.window h large big sm (fun _ => s.bounds) ?_
  intro w e
  obtain ⟨rfl,rfl⟩ := Piece.rack.inj e
  exact s.stem.2

end VertexDecision.Universal.Garage

