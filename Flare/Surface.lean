import Flare.Local

noncomputable section
namespace Flare
open Sections Relation
open scoped Classical

inductive Hull (p : V3 → Prop) : V3 → Prop where
  | vertex {x} : p x → Hull p x
  | between {x y : V3} (t : ℝ) : 0 < t → t < 1 → Hull p x → Hull p y →
      Hull p ((1-t) • x + t • y)

theorem Hull.mono {s t : V3 → Prop} (h : ∀ x, s x → t x) {p : V3} (hp : Hull s p) :
    Hull t p := by
  induction hp with
  | vertex v => exact .vertex (h _ v)
  | between u a b _ _ hx hy => exact .between u a b hx hy

theorem affine (l : Form) (x y : V3) (t : ℝ) :
    l.atPt ((1-t) • x + t • y) = (1-t)*l.atPt x + t*l.atPt y := by
  simp [Form.atPt]
  ring

theorem Hull.low {s : V3 → Prop} (l : Form) (h : ∀ x, s x → l.atPt x ≤ 0)
    {p : V3} (hp : Hull s p) : l.atPt p ≤ 0 := by
  induction hp with
  | vertex v => exact h _ v
  | between u a b _ _ hx hy =>
    rw [affine]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr b.le) hx)
      (mul_nonpos_of_nonneg_of_nonpos a.le hy)

theorem Hull.high {s q : V3 → Prop} (l : Form)
    (h : ∀ x, s x → 0 ≤ l.atPt x ∧ (l.atPt x = 0 → q x))
    {p : V3} (hp : Hull s p) : 0 ≤ l.atPt p ∧ (l.atPt p = 0 → Hull q p) := by
  induction hp with
  | vertex v => exact ⟨(h _ v).1, fun e => .vertex ((h _ v).2 e)⟩
  | @between x y u a b _ _ hx hy =>
    rw [affine]
    have c := sub_pos.mpr b
    have m := mul_nonneg c.le hx.1
    have k := mul_nonneg a.le hy.1
    refine ⟨add_nonneg m k, fun e => .between u a b (hx.2 ?_) (hy.2 ?_)⟩
    · exact (mul_eq_zero.mp (show (1-u)*l.atPt x = 0 by linarith)).resolve_left c.ne'
    · exact (mul_eq_zero.mp (show u*l.atPt y = 0 by linarith)).resolve_left a.ne'

theorem common_hull {s t q : V3 → Prop} (sep : Separated s t)
    (h : ∀ x, s x → t x → q x) {p : V3} (hs : Hull s p) (ht : Hull t p) : Hull q p := by
  obtain ⟨l,a,b⟩ := sep
  have k := Hull.high (q := q) l (fun x hx => ⟨(a x hx).1, fun e => h x hx ((a x hx).2 e)⟩) hs
  exact k.2 (le_antisymm (Hull.low l b ht) k.1)

variable {V F : Type}

def ExactlyTwo {α : Type} (p : α → Prop) :=
  ∃ a b, a ≠ b ∧ ∀ x, p x ↔ x = a ∨ x = b

def linkNodes (uses : F → V → Prop) (adj : V → V → Prop) (x : V) : F ⊕ V → Prop
  | .inl f => uses f x
  | .inr y => adj x y

def linkEdges (uses : F → V → Prop) (adj : V → V → Prop) (x : V) : F ⊕ V → F ⊕ V → Prop
  | .inl f, .inr y | .inr y, .inl f => uses f x ∧ adj x y ∧ uses f y
  | _, _ => False

def FaceOn (pos : V → V3) (uses : F → V → Prop) (f : F) (p : V3) :=
  ∃ x, uses f x ∧ pos x = p

def Across (s t : V3 → Prop) :=
  ∃ l : Form, (∀ p, s p → l.atPt p = 0) ∧ ∃ p, t p ∧ l.atPt p ≠ 0

structure PolyhedralSphere [Fintype V] [Fintype F] (face : F → V3 → Prop)
    (pos : V → V3) (uses : F → V → Prop) (adj : V → V → Prop) : Prop where
  distinct : Function.Injective pos
  corners : face = FaceOn pos uses
  planar : ∀ f, ∃ l : Form, (∀ p, face f p → l.atPt p = 0) ∧ ∃ p, l.atPt p ≠ 0
  occupied : ∀ f, ∃ x, uses f x
  surface : ∀ x, ∃ f, uses f x
  simple : ∀ x, ¬adj x x
  both : ∀ x y, adj x y → adj y x
  twoSides : ∀ x f, uses f x → ExactlyTwo fun y => adj x y ∧ uses f y
  boundary : ∀ f x y, uses f x → uses f y →
    ReflTransGen (fun a b => adj a b ∧ uses f a ∧ uses f b) x y
  convex : ∀ f a b, adj a b → uses f a → uses f b →
    ∃ l : Form, l.atPt (pos a) = 0 ∧ l.atPt (pos b) = 0 ∧
      ∀ c, uses f c → c ≠ a → c ≠ b → 0 < l.atPt (pos c)
  proper : ∀ f g p, Hull (face f) p ∧ Hull (face g) p ↔ Hull (fun q => face f q ∧ face g q) p
  shared : ∀ f g a b, f ≠ g → a ≠ b → uses f a → uses f b → uses g a → uses g b →
    adj a b ∧ ∀ c, uses f c → uses g c → c = a ∨ c = b
  nonflat : ∀ f g a b, f ≠ g → a ≠ b → uses f a → uses f b → uses g a → uses g b →
    Across (face f) (face g) ∨ Across (face g) (face f)
  closed : ∀ x y, adj x y → ExactlyTwo fun f => uses f x ∧ uses f y
  links : ∀ x a b, linkNodes uses adj x a → linkNodes uses adj x b →
    ReflTransGen (linkEdges uses adj x) a b
  connected : ∀ a b, ReflTransGen adj a b
  euler : 2 * (Fintype.card V + Fintype.card F) =
    Fintype.card {p : V × V // adj p.1 p.2} + 4
  size : 4 ≤ Fintype.card V
  threeConnected : ∀ a b c d, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ReflTransGen (fun x y => adj x y ∧ x ≠ c ∧ x ≠ d ∧ y ≠ c ∧ y ≠ d) a b

end Flare
