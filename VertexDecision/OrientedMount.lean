import VertexDecision.KeptOrder

noncomputable section
namespace VertexDecision.Branches
open Flare

structure FaceRule where
  allow : (V3 → Prop) → (V3 → V2) → Prop
  motion : ∀ {s g}, allow s g → ∀ (R : Turn) (o z : V2),
    allow s (fun x => R.move o (g x) + z)

variable {F H : Type} {shape : F → V3 → Prop} {other : H → V3 → Prop}
    {d : Development shape} {u : Development other} {T : FaceRule}

def Follows (T : FaceRule) (d : Development shape) := ∀ i, T.allow (shape i) (d.place i)

theorem Follows.rotate (h : Follows T d) (R : Turn) (o : V2) :
    Follows T (R.rotate o d) := by
  intro i
  change T.allow (shape i) (R.move o ∘ d.place i)
  simpa only [add_zero,Function.comp_def] using T.motion (h i) R o 0

theorem turn_shift_front (R : Turn) (o z a c x : V2) :
    front (R.move o a + z) (R.move o c + z) (R.move o x + z) = front a c x := by
  rw [front,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,R.oriented]
  rfl

theorem flip_front (a c x : V2) :
    front (flipPoint a) (flipPoint c) (flipPoint x) = -front a c x := by
  simp only [front,Plane.det,flipPoint,Prod.fst_sub,Prod.snd_sub]
  ring

theorem reverse_front (a c x : V2) : front c a x = -front a c x := by
  simp only [front,Plane.det,Prod.fst_sub,Prod.snd_sub]
  ring

theorem flip_sq (p q : V2) : sq2 (flipPoint p-flipPoint q) = sq2 (p-q) := by
  simp only [sq2,dot2,flipPoint,Prod.fst_sub,Prod.snd_sub]
  ring

theorem flip_dot (p q : V2) : dot2 (flipPoint p) (flipPoint q) = dot2 p q := by
  simp [dot2,flipPoint]

theorem flipped_support {S : Set V2} {p n : V2} (h : Cell.Support S p n) :
    Cell.Support (flipPoint '' S) (flipPoint p) (flipPoint n) := by
  refine ⟨⟨_,h.1,rfl⟩,?_,?_⟩
  · intro e
    apply h.2.1
    have t := congrArg flipPoint e
    change n = (0,0)
    simpa [flipPoint] using t
  rintro _ ⟨q,a,rfl⟩
  rw [flip_dot,flip_dot]
  exact h.2.2 q a

theorem flipped_almost {S : Set V2} {p q : V2} {ε : ℝ} (h : Cell.Almost S p q ε) :
    Cell.Almost (flipPoint '' S) (flipPoint p) (flipPoint q) ε := by
  obtain ⟨n,m,a,b,c,k⟩ := h
  have e : Plane.det (flipPoint n) (flipPoint m) = -Plane.det n m := by
    simp only [Plane.det,flipPoint]
    ring
  refine ⟨_,_,flipped_support a,flipped_support b,?_,?_⟩
  · rwa [flip_dot]
  rwa [e,abs_neg,flip_dot]

theorem Filler.follow (s : Filler)
    (h : T.allow s.shape s.copy ∨ T.allow s.shape (flipPoint ∘ s.copy)) :
    ∃ d : Development (oneFace s.shape), Both d () () s.P s.Q s.L s.ε ∧ Follows T d := by
  have choice : ∃ g : V3 → V2, T.allow s.shape g ∧
      (∀ x y, s.shape x → s.shape y → sq2 (g x-g y) = sq3 (x-y)) ∧
      Cell.Almost (g '' {x | s.shape x}) (g s.P) (g s.Q) s.ε := by
    rcases h with a|a
    · exact ⟨_,a,s.rigid,s.supports⟩
    refine ⟨_,a,?_,?_⟩
    · intro x y hx hy
      rw [Function.comp_apply,Function.comp_apply,flip_sq]
      exact s.rigid _ _ hx hy
    rw [Set.image_comp]
    exact flipped_almost s.supports
  obtain ⟨g,ok,rigid,sp⟩ := choice
  let d := single s.shape g rigid
  have eq : points d = g '' {x | s.shape x} := by
    ext z
    constructor
    · rintro ⟨⟨⟩,x,h,rfl⟩
      exact ⟨x,h,rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact ⟨(),x,h,rfl⟩
  obtain ⟨_,_,q⟩ := s.child
  obtain ⟨R,test⟩ := orient_filler d (single_connected _ _ rigid) s.first s.second
    (by rw [eq]; exact sp) q.positive (fun _ x hx =>
      (rigid x s.Q hx s.second).le.trans (s.diameter _ hx))
  have keep : Follows T d := fun _ => ok
  exact ⟨_,test,keep.rotate R _⟩

variable {P A C : V3} {L ε : ℝ} {a c : V2}

theorem FlatPanel.strict_front (h : FlatPanel P A C L ε a c) :
    front a c 0 < 0 := by
  have t := mul_pos h.pos (sub_pos.mpr h.upper)
  simp only [front,Plane.det,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,h.vertical]
  linarith

def lead (rev : Bool) (A C : V3) := if rev then C else A
def trail (rev : Bool) (A C : V3) := if rev then A else C

theorem triangle_reverse (P A C : V3) (rev : Bool) :
    triangle P (lead rev A C) (trail rev A C) = triangle P A C := by
  funext x
  cases rev <;> simp only [lead,trail,triangle,ite_true,Bool.false_eq_true,ite_false]
  apply propext
  tauto

theorem crown_reverse (A C W : V3) (rev : Bool) :
    triangle (lead rev A C) (trail rev A C) W = triangle A C W := by
  funext x
  cases rev <;> simp only [lead,trail,triangle,ite_true,Bool.false_eq_true,ite_false]
  apply propext
  tauto

theorem FlatPanel.directed (h : ∃ a c, FlatPanel P A C L ε a c) (rev : Bool) :
    ∃ a c, FlatPanel P (lead rev A C) (trail rev A C) L ε a c := by
  cases rev
  · exact h
  obtain ⟨_,_,t⟩ := h
  exact ⟨_,_,t.swap⟩

theorem LongEdge.reverse (h : LongEdge (C-A)) : LongEdge (A-C) := by
  rw [← neg_sub C A]
  exact ⟨by simpa only [Prod.fst_neg,abs_neg] using h.nonzero,
    by simpa only [Prod.fst_neg,Prod.snd_neg,abs_neg] using h.transverse,
    by simpa only [Prod.fst_neg,Prod.snd_neg,abs_neg] using h.vertical⟩

theorem spare_directed (d : Development shape) (f : F) (h : Ready d f A C)
    (finite : FiniteFace (shape f)) (rev : Bool) :
    ∃ s : Spare, s.shape = shape f ∧ s.A = lead rev A C ∧ s.C = trail rev A C := by
  cases rev
  · exact ⟨⟨_,finite,A,C,h.left,h.right,h.long,d.place f,d.rigid f,h.panel⟩,rfl,rfl,rfl⟩
  refine ⟨⟨_,finite,C,A,h.right,h.left,h.long.reverse,flipPoint ∘ d.place f,?_,?_⟩,rfl,rfl,rfl⟩
  · intro x y hx hy
    rw [Function.comp_apply,Function.comp_apply,flip_sq]
    exact d.rigid _ _ _ hx hy
  intro x hx
  simp only [Function.comp_apply,flip_front,reverse_front (d.place f A),neg_neg]
  exact h.panel x hx

def Filler.directed (s : Filler) (left right : Bool) : Filler :=
  {s with
   A := lead left s.A s.C
   C := trail left s.A s.C
   B := lead right s.B s.E
   E := trail right s.B s.E
   child := FlatPanel.directed s.child left
   parent := FlatPanel.directed s.parent right}

namespace Stock
open Cap Cap.Links DiskSection
variable {D E : Type} (m : Stock D E) (rev : D → Index → Bool)

def directed : Stock D E where
  toDock := m.toDock
  tip := m.tip
  side := m.side
  wall := m.wall
  A z i := lead (rev z i) (m.A z i) (m.C z i)
  C z i := trail (rev z i) (m.A z i) (m.C z i)
  spare z i := by
    obtain ⟨p,⟨d,h⟩,⟨j,k⟩,x,y,size⟩ := m.spare z i
    have e : p.shape p.outgoing = m.side z i :=
      (congrArg p.shape ((Nat.card_eq_one_iff_unique.mp size).1.elim p.outgoing j)).trans k
    obtain ⟨s,a,b,c⟩ := spare_directed d _ h (p.corners _) (rev z i)
    rw [x,y] at b c
    exact ⟨s.pack,s.develops,⟨(),a.trans e⟩,b,c,by change Nat.card Unit = 1; simp⟩
  attach u ne := by
    obtain ⟨f,w,a,b,x,y,r,t⟩ := m.attach u ne
    let l := rev (m.G.port u) (m.slot u)
    let g := rev (m.G.port (opp u)) (m.slot (opp u))
    refine ⟨f.directed l g,w,?_,?_,?_,?_,?_,?_⟩
    · exact (triangle_reverse f.P f.A f.C l).trans a
    · exact (triangle_reverse f.Q f.B f.E g).trans b
    all_goals simp only [Filler.directed,x,y,r,t,l,g]

theorem directed_crown (z : D) (i : Index) (W : V3) :
    (m.directed rev).crown z i W = m.crown z i W :=
  crown_reverse _ _ _ _

variable {m}

theorem SocketAt.directed {X} (h : m.SocketAt X) : (m.directed rev).SocketAt X :=
  fun v => (triangle_reverse _ _ _ _).trans (h v)

theorem entry.directed {v P L ε} (h : m.entry v P L ε) :
    (m.directed rev).entry v P L ε :=
  ⟨(triangle_reverse _ _ _ _).trans h.1, FlatPanel.directed h.2 _⟩

theorem Schedule.directed [Fintype D] {n w} (h : m.Schedule n w) :
    (m.directed rev).Schedule n w := by
  refine ⟨h.origin,?_,?_,h.side,h.wall,h.allowed,h.tall,h.tip⟩
  · intro z i
    change Box _ (lead (rev z i) _ _)
    unfold lead
    split
    · exact h.right _ _
    exact h.left _ _
  intro z i
  change Box _ (trail (rev z i) _ _)
  unfold trail
  split
  · exact h.left _ _
  exact h.right _ _

end Stock
end VertexDecision.Branches
