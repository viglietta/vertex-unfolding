import VertexDecision.FillerMount
import Mathlib.Data.Fintype.Sigma

noncomputable section
namespace VertexDecision.Branches
open Flare Filter

def FiniteFace (s : V3 → Prop) := Set.Finite {x | s x}

variable {F : Type}
section
variable {shape : F → V3 → Prop}

theorem finite_add (faces : ∀ i, FiniteFace (shape i)) (A C W : V3) :
    ∀ j, FiniteFace (addFace shape A C W j) := by
  rintro (_|i)
  · exact (Set.finite_singleton W).insert C |>.insert A
  · exact faces i

theorem face_bounds (faces : ∀ i, FiniteFace (shape i)) :
    ∃ w : F → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ i x y, shape i x → shape i y → sq3 (x-y) ≤ (w i)^2 := by
  have each (i : F) : ∃ r : ℝ, 0 ≤ r ∧ ∀ x y, shape i x → shape i y → sq3 (x-y) ≤ r^2 := by
    let _ := (faces i).fintype
    have test : ∀ᶠ r : ℝ in atTop, ∀ x y : {x // shape i x}, sq3 (x.val-y.val) ≤ r^2 := by
      apply eventually_all.mpr
      intro x
      apply eventually_all.mpr
      intro y
      filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (sq3 (x.val-y.val))]
        with r hr low
      exact low.trans (by nlinarith only [hr])
    obtain ⟨r,rp,h⟩ := ((eventually_ge_atTop (0:ℝ)).and test).exists
    exact ⟨r,rp,fun x y hx hy => h ⟨x,hx⟩ ⟨y,hy⟩⟩
  choose w test using each
  exact ⟨w,fun i => (test i).1,fun i => (test i).2⟩

end

structure Pack where
  Face : Type
  finite : Fintype Face
  shape : Face → V3 → Prop
  corners : ∀ i, FiniteFace (shape i)
  outgoing : Face
  A : V3
  C : V3

def Pack.Develops (u : Pack) :=
  ∃ d : Development u.shape, Ready d u.outgoing u.A u.C

structure TipChoice where
  O : V3
  allowed : V3 → Prop
  high : ∀ m : ℝ, ∃ T : ℝ, m ≤ T ∧ ∃ W, Tall O W T ∧ allowed W

theorem TipChoice.choose (t : TipChoice) {R : V3 → Prop}
    (h : ∀ᶠ T : ℝ in atTop, ∀ W, Tall t.O W T → R W) :
    ∃ W, t.allowed W ∧ R W := by
  obtain ⟨m,f⟩ := eventually_atTop.1 h
  obtain ⟨T,tm,W,tall,allowed⟩ := t.high m
  exact ⟨W,allowed,f T tm W tall⟩

structure Spare where
  shape : V3 → Prop
  corners : FiniteFace shape
  A : V3
  C : V3
  left : shape A
  right : shape C
  long : LongEdge (C-A)
  copy : V3 → V2
  rigid : ∀ x y, shape x → shape y → sq2 (copy x-copy y) = sq3 (x-y)
  support : ∀ x, shape x → front (copy A) (copy C) (copy x) ≤ 0

def Spare.pack (s : Spare) : Pack :=
  ⟨Unit,inferInstance,oneFace s.shape,fun _ => s.corners,(),s.A,s.C⟩

theorem Spare.develops (s : Spare) : s.pack.Develops := by
  obtain ⟨R,h⟩ := unused_panel s.shape s.copy s.rigid s.left s.right s.long s.support
  exact ⟨R.rotate _ (single s.shape s.copy s.rigid),h⟩

structure Filler where
  shape : V3 → Prop
  corners : FiniteFace shape
  copy : V3 → V2
  rigid : ∀ x y, shape x → shape y → sq2 (copy x-copy y) = sq3 (x-y)
  L : ℝ
  ε : ℝ
  P : V3
  Q : V3
  first : shape P
  second : shape Q
  diameter : ∀ x, shape x → sq3 (x-Q) ≤ (L/2)^2
  supports : Cell.Almost (copy '' {x | shape x}) (copy P) (copy Q) ε
  A : V3
  C : V3
  B : V3
  E : V3
  child : ∃ a c, FlatPanel P A C L ε a c
  parent : ∃ b e, FlatPanel Q B E L ε b e

theorem Filler.oriented (s : Filler) :
    ∃ d : Development (oneFace s.shape), Both d () () s.P s.Q s.L s.ε := by
  let d := single s.shape s.copy s.rigid
  have eq : points d = s.copy '' {x | s.shape x} := by
    ext z
    constructor
    · rintro ⟨⟨⟩,x,h,rfl⟩
      exact ⟨x,h,rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact ⟨(),x,h,rfl⟩
  have support : Cell.Almost (points d) (d.place () s.P) (d.place () s.Q) s.ε := by
    rw [eq]
    exact s.supports
  obtain ⟨_,_,h⟩ := s.child
  obtain ⟨R,test⟩ := orient_filler d (single_connected _ _ s.rigid)
    s.first s.second support h.positive (fun _ x hx =>
      (s.rigid x s.Q hx s.second).le.trans (s.diameter _ hx))
  exact ⟨_,test⟩

variable {k : ℕ}

def Filler.pack (s : Filler) (child : Fin k → Pack) (W : V3) : Pack where
  Face := Option (Option (Option Unit) ⊕ (Σ i, Option (child i).Face))
  finite := by
    letI : ∀ i, Fintype (child i).Face := fun i => (child i).finite
    infer_instance
  shape := addFace (diskShape (addFace (oneFace s.shape) s.P s.A s.C)
    (fun i => (child i).shape) s.A s.C (fun i => (child i).A)
    (fun i => (child i).C) W) s.Q s.B s.E
  corners := by
    apply finite_add
    rintro (i|⟨i,j⟩)
    · exact finite_add (finite_add (shape := oneFace s.shape)
        (fun _ => s.corners) s.P s.A s.C) s.A s.C W i
    · exact finite_add (child i).corners (child i).A (child i).C W j
  outgoing := none
  A := s.B
  C := s.E

theorem Filler.high (s : Filler) (pos : 0 < k)
    (child : Fin k → Pack) (ind : ∀ i, (child i).Develops) (O : V3) :
    ∀ᶠ T : ℝ in atTop, ∀ W, Tall O W T → (s.pack child W).Develops := by
  let _ : ∀ i, Fintype (child i).Face := fun i => (child i).finite
  choose u ready using ind
  choose w wp width using fun i => face_bounds (child i).corners
  obtain ⟨a,c,left⟩ := s.child
  obtain ⟨b,e,right⟩ := s.parent
  have h := preserve_other_side (shape := oneFace s.shape) (f := ()) (g := ()) (Q := s.Q)
    pos O (fun i => (child i).A) (fun i => (child i).C) (fun i => (child i).outgoing)
    w wp width left
  filter_upwards [h] with T wide
  intro W tall
  obtain ⟨d,pair⟩ := s.oriented
  obtain ⟨D,_,back⟩ := wide W tall d pair u ready
  obtain ⟨E,hE,_⟩ := add_panel back right
  exact ⟨E,hE⟩

inductive DiskTree
  | spare (s : Spare)
  | node (s : Filler) (tip : TipChoice) {k : ℕ} (pos : 0 < k) (child : Fin k → DiskTree)

inductive Built : DiskTree → Pack → Prop
  | spare (s : Spare) : Built (.spare s) s.pack
  | node (s : Filler) (tip : TipChoice) {k : ℕ} (pos : 0 < k)
      (tree : Fin k → DiskTree) (child : Fin k → Pack) (W : V3)
      (prev : ∀ i, Built (tree i) (child i)) (allowed : tip.allowed W) :
      Built (.node s tip pos tree) (s.pack child W)

theorem DiskTree.build (tree : DiskTree) : ∃ d, Built tree d ∧ d.Develops := by
  induction tree with
  | spare s => exact ⟨_,.spare s,s.develops⟩
  | node s tip pos trees ih =>
    choose child prev h using ih
    obtain ⟨W,allowed,dev⟩ := tip.choose (s.high pos child h tip.O)
    exact ⟨_,.node s tip pos trees child W prev allowed,dev⟩

structure RootDisk (L ε : ℝ) where
  k : ℕ
  pos : 0 < k
  P : V3
  A : V3
  C : V3
  panel : ∃ a c, FlatPanel P A C L ε a c
  trees : Fin k → DiskTree
  tip : TipChoice

variable {L ε : ℝ}

structure BuiltRoot (r : RootDisk L ε) where
  child : Fin r.k → Pack
  prev : ∀ i, Built (r.trees i) (child i)
  W : V3
  allowed : r.tip.allowed W

namespace BuiltRoot

variable {r : RootDisk L ε}

abbrev Faces (u : BuiltRoot r) (F : Type) :=
  Option (Option F) ⊕ (Σ i, Option (u.child i).Face)

def shape (u : BuiltRoot r) (s : F → V3 → Prop) : u.Faces F → V3 → Prop :=
  diskShape (addFace s r.P r.A r.C) (fun i => (u.child i).shape)
    r.A r.C (fun i => (u.child i).A) (fun i => (u.child i).C) u.W

def inc (u : BuiltRoot r) (i : F) : u.Faces F := .inl (some (some i))

def Extends (u : BuiltRoot r) (s : F → V3 → Prop) (f : F) :=
  ∀ d : Development s, Backed d f r.P L ε →
    ∃ D : Development (u.shape s), Extended d D u.inc

end BuiltRoot

theorem RootDisk.build (r : RootDisk L ε) (s : F → V3 → Prop) (f : F) :
    ∃ u : BuiltRoot r, u.Extends s f := by
  choose child prev ind using fun i => (r.trees i).build
  let _ : ∀ i, Fintype (child i).Face := fun i => (child i).finite
  choose u ready using ind
  choose w wp width using fun i => face_bounds (child i).corners
  obtain ⟨a,c,panel⟩ := r.panel
  have h := mount_side (shape := s) (f := f) r.pos r.tip.O
    (fun i => (child i).A) (fun i => (child i).C) (fun i => (child i).outgoing)
    w wp width panel
  obtain ⟨W,allowed,test⟩ := r.tip.choose h
  refine ⟨⟨child,prev,W,allowed⟩,?_⟩
  intro d back
  obtain ⟨D,e,_⟩ := test d back u ready
  exact ⟨D,e⟩

theorem both_trees (r t : RootDisk L ε) (s : F → V3 → Prop) (f g : F) :
    ∃ (u : BuiltRoot r) (v : BuiltRoot t),
      ∀ d : Development s, Both d f g r.P t.P L ε →
      ∃ D : Development (v.shape (u.shape s)), D.connected ∧
        ∀ i, D.place (v.inc (u.inc i)) = d.place i := by
  obtain ⟨u,left⟩ := r.build s f
  obtain ⟨v,right⟩ := t.build (u.shape s) (u.inc g)
  refine ⟨u,v,?_⟩
  intro d both
  obtain ⟨E,ext⟩ := left d both.first
  obtain ⟨D,h⟩ := right _ (both.across ext)
  let q := d.place g t.P
  refine ⟨half.rotate q D,h.connected,?_⟩
  intro i
  funext x
  change half.move q (D.place (v.inc (u.inc i)) x) = _
  rw [h.old]
  change half.move q (half.move q (E.place (u.inc i) x)) = _
  rw [half_twice,ext.old]

theorem both_from_supports (r t : RootDisk L ε) (s : F → V3 → Prop) (f g : F)
    (fp : s f r.P) (gq : s g t.P) :
    ∃ (u : BuiltRoot r) (v : BuiltRoot t),
      ∀ d : Development s, d.connected →
      Cell.Almost (points d) (d.place f r.P) (d.place g t.P) ε →
      (∀ i x, s i x → sq2 (d.place i x-d.place g t.P) ≤ (L/2)^2) →
      ∃ (D : Development (v.shape (u.shape s))) (R : Turn), D.connected ∧
        ∀ i, D.place (v.inc (u.inc i)) = R.move (d.place f r.P) ∘ d.place i := by
  obtain ⟨u,v,h⟩ := both_trees r t s f g
  obtain ⟨_,_,panel⟩ := r.panel
  refine ⟨u,v,?_⟩
  intro d conn supports radius
  obtain ⟨R,pair⟩ := orient_filler d conn fp gq supports panel.positive radius
  obtain ⟨D,con,old⟩ := h _ pair
  exact ⟨D,R,con,old⟩

end VertexDecision.Branches
