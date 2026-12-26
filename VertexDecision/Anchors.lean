import VertexDecision.Posts

namespace VertexDecision.Trace.Build
open Flare Lock.Plate VertexDecision.Array

def poleAt (p : Port) := if p.left then p.direction else flip p.direction

@[simp] theorem pole_peer (p : Port) : poleAt p.peer = flip (poleAt p) := by
  unfold poleAt Port.peer Port.direction
  cases p.left <;> simp

theorem pole_out (p : Port) : (poleAt p).unit = p.outward := by
  unfold poleAt Port.outward
  cases p.left <;> simp

theorem lead_in (p : Port) (k : ℤ) : advance (p.point k) (flip (poleAt p)) = p.point (k-1) := by
  unfold Port.point poleAt
  cases p.left <;> cases p.direction <;> apply Prod.ext <;>
    simp [advance,flip,Pole.ray] <;> ring

theorem pole_eq (p : Port) (k : ℤ) : p.point k = (poleAt p).ray k + p.base := by
  unfold Port.point poleAt
  cases p.left <;> cases p.direction <;> apply Prod.ext <;> simp [flip,Pole.ray] <;> ring

def hingePost (l : Bool) (i : ℕ) : Post :=
  let x := if i < 7 then min i 4 else 0
  let y := if i < 7 then min (6-i) 2 else 1
  if l then ⟨(x,y),.bottom⟩ else ⟨(-(x:ℤ),-(y:ℤ)),.top⟩

def bankPost (l : Bool) (i : ℕ) : Post :=
  let y : ℤ := if l then -25 else 25
  if h : i < 17 then
    let j : Seat := ⟨i,h⟩
    let cy := (yc j)/2
    ⟨(xc j/2,y+(if l then -cy else cy)),.top⟩
  else if i = 17 then ⟨(-1,y),.right⟩ else ⟨(1,y),.left⟩

variable {r : RodKind} {l : Bool} {a : Pole}
    {n m : ℕ} {Q : Fin m → Equation (Fin n)}

def Head.location (a : Pole) (i : Head r l) : Post :=
  match r with
  | .compare => ⟨a.ray 1,flip a⟩
  | .hinge => hingePost l i.val
  | .bar => bankPost l i.val

def oriented (a : Pole) (r : RodKind) (l : Bool) :=
  match r with
  | .compare => True
  | .hinge => a = (if l then Pole.top else Pole.bottom)
  | .bar => a = (if l then Pole.bottom else Pole.top)

theorem Tap.oriented (p : Tap Q) : oriented (poleAt p.port) p.kind p.left := by
  by_cases h : p.kind = .hinge
  · obtain ⟨e,t⟩ := Tap.source p h
    generalize q : p.left = b at t
    subst p
    rcases e with (j|ij)|ij <;> cases b <;> rfl
  obtain ⟨⟨z,i,b⟩,d,u,e⟩ := p
  change d.kind ≠ .hinge at h
  change code Q z i = some d at e
  cases d with
  | check t => trivial
  | hinge => contradiction
  | bar f =>
    have g : i = 0 ∧ z.swap = false := by
      cases z <;> simp only [code,pair,testPin,Slot.swap] at e ⊢
      all_goals repeat' first | assumption | contradiction | split at e | simp at e | constructor
    change Build.oriented (poleAt ⟨z,i,b⟩) .bar b
    rw [g.1]
    cases b <;> simp [Build.oriented,poleAt,Port.direction,g.2,choice,designs,flip]

def Together (a b : Post) : Socket → Socket → Prop
  | .face p, .face q => a.contact b p q
  | _, _ => True

instance together_dec (a b : Post) (s t : Socket) : Decidable (Together a b s t) := by
  cases s <;> cases t <;> simp only [Together] <;> infer_instance

def Head.aboveAt (a : Pole) (i : Head r l) : Post :=
  match prev i with
  | some j => location a j
  | none => ⟨a.ray r.start,a⟩

theorem Head.geometry (h : oriented a r l) (i : Head r l) :
    Together (aboveAt a i) (location a i) (row i).fromSide (row i).into := by
  revert i
  cases r
  · cases a <;> cases l <;> decide
  · unfold oriented at h
    rw [h]
    cases l <;> decide
  · unfold oriented at h
    rw [h]
    cases l <;> decide

def setting (p : Tap Q) : Branch p.kind p.left → Post
  | .inl i => ⟨p.port.point (Wire.pos i),poleAt p.port⟩
  | .inr i => (Head.location (poleAt p.port) i).offset p.port.base

theorem internal {p : Tap Q} {i j : Branch p.kind p.left} (e : Branch.parent i = some j) :
    Together (setting p j) (setting p i) (Branch.leave i) (Branch.enter i) := by
  rcases i with w|u
  · simp [Branch.parent] at e
    obtain ⟨b,d,rfl⟩ := e
    have f : Wire.pos w = Wire.pos b-1 := by unfold Wire.pos; have := Wire.inv.mp d; omega
    exact ⟨by rw [setting,setting,f]; exact lead_in _ _,flip_flip _⟩
  have a := Head.geometry p.oriented u
  have eq : setting p j = (Head.aboveAt (poleAt p.port) u).offset p.port.base := by
    rcases j with t|t
    · obtain ⟨none,rfl⟩ := Branch.prev_wire e
      rw [setting,Wire.last_pos,pole_eq,Head.aboveAt,none]
      rfl
    · rw [setting,Head.aboveAt,Branch.prev_head.mp e]
  rw [eq,setting,Branch.enter,Branch.leave]
  cases x : (Head.row u).fromSide <;> cases y : (Head.row u).into <;> rw [x,y] at a
  all_goals first | exact Post.move a _ | trivial

def posts (Q : Fin m → Equation (Fin n)) : Main Q → Post
  | .inl g => ⟨padAt g,.top⟩
  | .inr ⟨p,i⟩ => setting p i

theorem grid_post {x y : Pt} (h : step x y) :
    Post.contact ⟨x,.top⟩ ⟨y,.top⟩ (direction x y) (direction y x) := by
  have eq (w : Pole) : side .top w = w := by cases w <;> rfl
  simp only [Post.contact,eq,dir_step h,true_and]
  conv_rhs => lhs; rw [← dir_step h]
  conv_rhs => rhs; rw [← advance_flip x (direction x y)]
  rw [dir_back]

theorem anchors (Q : Fin m → Equation (Fin n)) (i : Edges Q) :
    Together (posts Q ((graph Q).left i)) (posts Q ((graph Q).right i))
      (leftFlag Q i) (rightFlag Q i) := by
  rcases i with g|⟨p,i⟩|e
  · exact grid_post (step_grid g)
  · simp only [graph,leftEnd,rightEnd,grow,leftFlag,rightFlag]
    cases e : Branch.parent i with
    | none =>
      rw [(Branch.root _).mp e]
      simp only [ite_true,posts,Branch.start,setting,Wire.begin_pos,Branch.enter,Together]
      have q : endIn p = flip (poleAt p.port) := by
        unfold endIn
        rw [show p.port.point 45 = advance (p.port.point 46) (flip (poleAt p.port))
          from (lead_in _ 46).symm,dir_back]
      have eq (w : Pole) : side .top w = w := by cases w <;> rfl
      rw [q]
      simp only [Post.contact,eq,flip_flip]
      exact ⟨lead_in _ 46,rfl⟩
    | some j =>
      simp only [posts,reduceCtorEq,ite_false]
      exact internal e
  · trivial

end VertexDecision.Trace.Build
