import Blooming.Frame
import Bloom.Chain

namespace Bloom.Spatial
noncomputable section

abbrev Time := {t : ℝ // 0 ≤ t ∧ t ≤ 1}

def time : Clock Time where
  le a b := a.val ≤ b.val
  start := ⟨0, le_refl _, zero_le_one⟩
  finish := ⟨1, zero_le_one, le_refl _⟩
  rev a := ⟨1-a.val,sub_nonneg.mpr a.property.2,sub_le_self _ a.property.1⟩
  first a := a.property.1
  last a := a.property.2
  flip := Subtype.ext (sub_zero _)
  inv _ := Subtype.ext (sub_sub_cancel _ _)
  anti _ _ h := sub_le_sub_left h _

structure Solid (n : Nat) where
  plane : Fin (n+1) → V
  offset : Fin (n+1) → ℝ
  tree : Tree n
  pin : Fin n → V
  unit : ∀ f, sq (plane f) = 1
  adjacent : ∀ i, 0 < 1 + dot (plane i.succ) (plane (tree.parent i))
  child : ∀ i, dot (plane i.succ) (pin i) = offset i.succ
  parent : ∀ i, dot (plane (tree.parent i)) (pin i) = offset (tree.parent i)

variable {n : Nat}
namespace Solid
variable (d : Solid n)

def contains (x : V) : Prop := ∀ f, dot (d.plane f) x ≤ d.offset f
def onFace (f : Fin (n+1)) (x : V) := d.contains x ∧ dot (d.plane f) x = d.offset f
def inside (f : Fin (n+1)) (x : V) :=
  d.onFace f x ∧ ∀ g, g ≠ f → dot (d.plane g) x < d.offset g
def vertex (x : V) := d.contains x ∧ ∀ y z, d.contains y → d.contains z → y + z = x+x → y=z
def rational (x : V) := ∃ a b c : ℚ, x = ((a:ℝ),(b:ℝ),(c:ℝ))

structure Input : Prop where
  volume : ∃ x, ∀ f, dot (d.plane f) x < d.offset f
  bounded : ∃ r, ∀ x, d.contains x → sq x ≤ r
  facets : ∀ f, ∃ x, d.inside f x
  vertices : ∃ vs : List V, (∀ x, x ∈ vs ↔ d.vertex x) ∧ ∀ x ∈ vs, rational x
  hinges : ∀ i, ∃ y, y ≠ d.pin i ∧ ∀ x, x = d.pin i ∨ x = y →
    d.onFace i.succ x ∧ d.onFace (d.tree.parent i) x

structure Point where
  face : Fin (n+1)
  p : V
  mem : d.onFace face p

def hinge (i : Fin n) : Hinge :=
  ⟨d.pin i, vector (d.plane i.succ) (d.plane (d.tree.parent i))⟩

def action : Action n Time V where
  clock := time
  act i t x := (d.hinge i).act t.val x
  initial i x := (d.hinge i).initial x
  cancel i t _ _ e := (d.hinge i).inj t.val e
  rigid i _ _ _ ne e t := (d.hinge i).fixed (fun h => ne (Subtype.ext h)) e t.val

def interior (a b : d.Point) :=
  a.face ≠ b.face ∧ d.inside a.face a.p ∧ d.inside b.face b.p

def motion := d.action.motion d.tree Point.face Point.p d.interior

def Shared (a b : d.Point) :=
  a.p = b.p ∧ ∃ i, a.face = i.succ ∧ b.face = d.tree.parent i
def Glued (a b : d.Point) := Walk (Undirected d.Shared) a b

def Net : Prop :=
  (∀ p, dot (d.plane 0) (d.motion.place (time.rest (flat n)) p) = d.offset 0) ∧
  ∀ p q, d.motion.Touch (time.rest (flat n)) p q ↔ d.Glued p q

def Promise := d.Input ∧ d.Net

theorem initial (p : d.Point) :
    d.motion.place (time.rest (folded n)) p = p.p := d.action.folded_place _ _

theorem safe : d.motion.Clear (time.rest (folded n)) := by
  intro a b e hit
  change d.motion.place (time.rest (folded n)) a = d.motion.place (time.rest (folded n)) b at hit
  rw [initial,initial] at hit
  have lt := e.2.2.2 a.face e.1
  rw [← hit,a.mem.2] at lt
  exact lt_irrefl _ lt

theorem strict_weak : Motion.Success d.motion.Strict → Motion.Success d.motion.Weak :=
  d.motion.success_weak d.safe

theorem strict_witness (s : Pose n) (i : Fin n) :
    ¬ d.motion.Strict s i ↔ ∃ t p q, ¬ d.motion.Touch (time.rest s) p q ∧
      d.motion.Touch (time.sweep s i t) p q :=
  d.action.one_time s i d.tree Point.face Point.p d.interior
    (fun t e => Subtype.ext (le_antisymm e t.property.1))

theorem dot_diff (a x y : V) : dot a (x-y) = dot a x - dot a y := by
  simp [dot]; ring

theorem fixes (i : Fin n) (x : V) (a : dot (d.plane i.succ) x = d.offset i.succ)
    (b : dot (d.plane (d.tree.parent i)) x = d.offset (d.tree.parent i)) (t : ℝ) :
    (d.hinge i).act t x = x := by
  have h : cross (d.hinge i).w (x-d.pin i) = 0 :=
    axis_of_faces (by rw [dot_diff,a,d.child,sub_self]) (by rw [dot_diff,b,d.parent,sub_self])
  change d.pin i + turn (d.hinge i).w t (x-d.pin i) = x
  rw [axis _ _ h,add_sub_cancel]

theorem shared_place (s : Fin n → Time) (p q : d.Point)
    (h : d.Shared p q) : d.motion.Touch s p q := by
  obtain ⟨eq,i,f,g⟩ := h
  have a := p.mem.2
  have b := q.mem.2
  rw [f] at a
  rw [g,← eq] at b
  change d.action.place s (d.tree.path p.face) p.p =
    d.action.place s (d.tree.path q.face) q.p
  rw [f,g,← eq,d.tree.step,Action.append]
  exact congrArg _ (d.fixes i p.p a b (s i).val)

theorem place_glued (s : Fin n → Time) (p q : d.Point)
    (h : d.Glued p q) : d.motion.Touch s p q := by
  unfold Glued at h
  induction h with
  | stay => rfl
  | step e _ ih =>
    apply Eq.trans _ ih
    rcases e with rfl|e|e
    · rfl
    · exact d.shared_place _ _ _ e
    · exact (d.shared_place _ _ _ e).symm

theorem lifts_plane (i : Fin n) (x : V) (hx : dot (d.plane i.succ) x = d.offset i.succ) :
    dot (d.plane (d.tree.parent i)) ((d.hinge i).act 1 x) = d.offset (d.tree.parent i) := by
  have a := dot_turn (d.hinge i).w 1 (d.plane i.succ) (x-d.pin i)
  have b : turn (d.hinge i).w 1 (d.plane i.succ) = d.plane (d.tree.parent i) :=
    normal (d.unit _) (d.unit _) (d.adjacent i)
  rw [b,dot_diff,hx,d.child,sub_self] at a
  change dot _ (d.pin i + turn (d.hinge i).w 1 (x-d.pin i)) = _
  rw [show ∀ a b c, dot a (b+c) = dot a b + dot a c by intros; simp [dot];ring,
    d.parent,a,add_zero]

theorem coplanar (p : d.Point) :
    dot (d.plane 0) (d.motion.place (time.rest (flat n)) p) = d.offset 0 := by
  let rest := time.rest (flat n)
  have lift (f : Fin (n+1)) : ∀ x, dot (d.plane f) x = d.offset f →
      dot (d.plane 0) (d.action.place rest (d.tree.path f) x) = d.offset 0 := by
    apply d.tree.visit (P:=fun g => ∀ x, dot (d.plane g) x = d.offset g →
      dot (d.plane 0) (d.action.place rest (d.tree.path g) x) = d.offset 0)
    · intro x hx; rw [d.tree.root]; exact hx
    intro i ih x hx
    rw [d.tree.step,Action.append]
    exact ih _ (d.lifts_plane i x hx)
  exact lift p.face _ p.mem.2

theorem net_iff : d.Net ↔ ∀ p q, d.motion.Touch (time.rest (flat n)) p q → d.Glued p q :=
  ⟨fun h p q => (h.2 p q).mp,fun h => ⟨d.coplanar,fun p q => ⟨h p q,d.place_glued _ p q⟩⟩⟩

end Solid
end
end Bloom.Spatial
