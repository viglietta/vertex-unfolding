import VertexDecision.RigidMotion

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock.Plate VertexDecision.Array

def Socket.isSide : Socket → Bool
  | .face _ => true
  | _ => false

def fixed {r : RodKind} {l : Bool} (i : Branch r l) := (Branch.enter i).isSide = true

theorem ascend {r : RodKind} {l : Bool} {i j : Branch r l}
    (h : Branch.parent i = some j) (e : fixed i) : fixed j := by
  rcases i with a|a <;> rcases j with b|b
  · rfl
  · simp [Branch.parent] at h
  · rfl
  · have t := Branch.prev_head.mp h
    have aux : ∀ r l, ∀ i : Head r l, (Head.row i).into.isSide = true →
        ((Head.prev i).map (fun j => (Head.row j).into.isSide)).getD true = true := by
      intro r l
      cases r <;> cases l <;> decide
    have k := aux r l a e
    simpa [t,fixed,Branch.enter] using k

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {s k : ℝ}
   {r : Scale s k} {f : Main Q → V2 → V2} {u v : Pole} {d : Motion}

def PlacedAt (Q : Fin m → Equation (Fin n)) (s k : ℝ) (f : Main Q → V2 → V2)
    (d : Motion) (a : Main Q) := Placed s (describe Q k a) (posts Q a) (f a) d

theorem cross_edge (h : Compressed (skeleton Q r) s f)
    (i : Edges Q) (l : leftFlag Q i = .face u) (w : rightFlag Q i = .face v) :
    PlacedAt Q s k f d ((graph Q).left i) ↔ PlacedAt Q s k f d ((graph Q).right i) := by
  have co : Coherent s (describe Q k ((graph Q).left i)) (describe Q k ((graph Q).right i))
      (f ((graph Q).left i)) (f ((graph Q).right i)) u v := h.aligned i u v l w
  have eq := h.joint i
  change f ((graph Q).left i) ((describe Q k _).atFlag s (leftFlag Q i).flag) =
    f ((graph Q).right i) ((describe Q k _).atFlag s (rightFlag Q i).flag) at eq
  rw [l,w] at eq
  have bound := matching Q k i
  have fit := anchors Q i
  rw [l,w] at bound fit
  obtain ⟨a,b,_⟩ := bound
  exact ⟨propagate r.pos (describe_ok Q r _) a fit co,
    propagate r.pos (describe_ok Q r _) b (Post.reverse fit) (co.rev eq)⟩

abbrev Site (L : ℕ) (v : Spine.Body L) := Pad L designs (node v)

theorem initial_edge {L : ℕ} (v : Spine.Body L) : Nonempty (PadEdge v) := by
  let a := (node v).origin 160
  let p : Pt := (4*a.1+2,4*a.2)
  have h : p ∈ carrier L designs (node v) :=
    ⟨a,(paths_join _ _ _).1,by simp [stamp,p,offset]⟩
  refine ⟨⟨⟨p,h⟩,?_⟩⟩
  intro e
  have t : p = (1,0)+anchor a := congrArg Subtype.val e
  simp [p,anchor] at t
  omega

theorem grid_equiv (h : Compressed (skeleton Q r) s f) (v : Spine.Body (n+3*m))
    (a b : Site (n+3*m) v) :
    PlacedAt Q s k f d (.inl ⟨v,a⟩) ↔ PlacedAt Q s k f d (.inl ⟨v,b⟩) := by
  have eq (i : PadEdge v) := cross_edge (d := d) h (.inl ⟨v,i⟩)
    (u := direction (padAt (trunk ⟨v,i⟩)) (padAt (crown ⟨v,i⟩)))
    (v := direction (padAt (crown ⟨v,i⟩)) (padAt (trunk ⟨v,i⟩))) rfl rfl
  induction (selected_tree _ _ (node v)).1 a b with
  | refl => rfl
  | tail _ u ih =>
    rcases u with ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ih.trans (eq i)
    · exact ih.trans (eq i).symm

theorem grid_motion (h : Compressed (skeleton Q r) s f) (v : Spine.Body (n+3*m)) :
    ∃ d : Motion, ∀ a : Site (n+3*m) v, PlacedAt Q s k f d (.inl ⟨v,a⟩) := by
  obtain ⟨i⟩ := initial_edge v
  let w := (⟨v,i⟩ : LatticeEdges (n+3*m))
  let u := direction (padAt (trunk w)) (padAt (crown w))
  let y := direction (padAt (crown w)) (padAt (trunk w))
  have e := h.aligned (.inl w) u y rfl rfl
  obtain ⟨d,p⟩ := find_motion (posts Q (.inl (trunk w))) e
  exact ⟨d,fun a => (grid_equiv (d := d) h v (trunk w).2 a).mp p⟩

theorem twig_motion (h : Compressed (skeleton Q r) s f) (p : Tap Q)
    (root : PlacedAt Q s k f d (.inl p.host))
    (i : Branch p.kind p.left) (e : fixed i) :
    PlacedAt Q s k f d (.inr ⟨p,i⟩) := by
  induction i using WellFounded.induction (measure Branch.rank).wf with
  | h i ih =>
    let t : Edges Q := .inr (.inl ⟨p,i⟩)
    have w : (rightFlag Q t).isSide = true := e
    obtain ⟨u,v,l,m⟩ : ∃ u v, leftFlag Q t = .face u ∧ rightFlag Q t = .face v := by
      have pair := matching Q k t
      cases a : leftFlag Q t <;> cases b : rightFlag Q t <;>
        rw [a,b] at pair <;> rw [b] at w <;> first | contradiction | exact ⟨_,_,rfl,rfl⟩
    apply (cross_edge h t l m).mp
    change PlacedAt Q s k f d (grow p i)
    unfold grow
    cases g : Branch.parent i with
    | none => exact root
    | some j => exact ih j (Branch.child g) (ascend g e)

theorem poses (h : Compressed (skeleton Q r) s f) :
    ∃ M : Spine.Body (n+3*m) → Motion,
      (∀ g : GridPieces (n+3*m), PlacedAt Q s k f (M g.1) (.inl g)) ∧
      (∀ p : Tap Q, ∀ i : Branch p.kind p.left,
        fixed i → PlacedAt Q s k f (M p.owner) (.inr ⟨p,i⟩)) := by
  choose M u using grid_motion h
  exact ⟨M,fun g => u _ _,fun p => twig_motion h p (u _ _)⟩

end VertexDecision.Trace.Build
