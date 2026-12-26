import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Flare.Sections

noncomputable section

abbrev Space := ℝ × ℝ × ℝ

structure Param where
  i : ℝ
  q : ℝ
  r : ℝ
  L : ℝ
  hi : 0 < i
  hq : i < q
  hr : 0 < r
  hL : 0 < L

inductive Corner where
  | P | R | S | A | C | E | G
  deriving DecidableEq, Fintype

inductive Panel where
  | pr | r | rs | sp | acg | ceg
  deriving DecidableEq, Fintype

open Corner Panel

theorem panel_count : Fintype.card Panel = 6 := by decide
theorem corner_count : Fintype.card Corner = 7 := by decide

def Param.point (p : Param) : Corner → Space
  | P => (0, 0, 0)
  | R => (1, 0, 0)
  | S => (1, 1, 0)
  | A => (0, 0, p.L)
  | C => (1 + p.i * p.L, 0, p.L)
  | E => (1 + p.q * (p.L+1), -p.r * (p.L+1), p.L+1)
  | G => (1 + p.q * p.L, 1 + p.q * p.L, p.L)

def vertices : Panel → List Corner
  | pr => [P,R,C,A]
  | r => [R,E,C]
  | rs => [R,S,G,E]
  | sp => [S,P,A,G]
  | acg => [A,C,G]
  | ceg => [C,E,G]

def Param.corners (p : Param) (f : Panel) (x : Space) : Prop :=
  ∃ v ∈ vertices f, p.point v = x

structure Form where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Form.atPt (l : Form) (x : Space) : ℝ :=
  l.a*x.1 + l.b*x.2.1 + l.c*x.2.2 + l.d

inductive Wall where
  | bottom | pr | r | rs | sp | acg | ceg | ic | iv
  deriving DecidableEq, Fintype

def Panel.wall : Panel → Wall
  | pr => .pr
  | r => .r
  | rs => .rs
  | sp => .sp
  | acg => .acg
  | ceg => .ceg

def Param.form (p : Param) : Wall → Form
  | .bottom => ⟨0,0,1,0⟩
  | .pr => ⟨0,1,0,0⟩
  | .r => ⟨p.r,p.q-p.i,-p.r*p.i,-p.r⟩
  | .rs => ⟨-1,0,p.q,1⟩
  | .sp => ⟨1,-1,0,0⟩
  | .acg => ⟨0,0,-1,p.L⟩
  | .ceg =>
      let y := 1+p.q*p.L
      let w := (p.q-p.i)*(p.L+1)*(y+p.r*p.L)
      ⟨y,-(p.q-p.i)*p.L,-y*p.i-w,w*p.L-y⟩
  | .ic =>
      let w := 1+p.r*(p.L+1)
      ⟨0,1,w,-w*p.L⟩
  | .iv => ⟨0,1,p.r,-p.r*p.L⟩

inductive Sign where
  | neg | zero | pos | any
  deriving DecidableEq

def sign : Wall → Corner → Sign
  | .bottom, P => .zero
  | .bottom, R => .zero
  | .bottom, S => .zero
  | .bottom, _ => .pos
  | .pr, P => .zero
  | .pr, R => .zero
  | .pr, A => .zero
  | .pr, C => .zero
  | .pr, E => .neg
  | .pr, _ => .pos
  | .r, R => .zero
  | .r, C => .zero
  | .r, E => .zero
  | .r, P => .neg
  | .r, A => .neg
  | .r, _ => .pos
  | .rs, R => .zero
  | .rs, S => .zero
  | .rs, E => .zero
  | .rs, G => .zero
  | .rs, _ => .pos
  | .sp, P => .zero
  | .sp, S => .zero
  | .sp, A => .zero
  | .sp, G => .zero
  | .sp, _ => .pos
  | .acg, A => .zero
  | .acg, C => .zero
  | .acg, G => .zero
  | .acg, E => .neg
  | .acg, _ => .pos
  | .ceg, C => .zero
  | .ceg, E => .zero
  | .ceg, G => .zero
  | .ceg, P => .any
  | .ceg, A => .neg
  | .ceg, _ => .pos
  | .ic, A => .zero
  | .ic, C => .zero
  | .ic, S => .any
  | .ic, P => .neg
  | .ic, R => .neg
  | .ic, _ => .pos
  | .iv, A => .zero
  | .iv, C => .zero
  | .iv, S => .any
  | .iv, G => .pos
  | .iv, _ => .neg

def Sign.is (s : Sign) (x : ℝ) : Prop :=
  match s with
  | .neg => x < 0
  | .zero => x = 0
  | .pos => 0 < x
  | .any => True

set_option maxHeartbeats 2000000 in
theorem Param.sign_correct (p : Param) (w : Wall) (v : Corner) :
    (sign w v).is ((p.form w).atPt (p.point v)) := by
  have hi := p.hi
  have hq := p.hq
  have hq0 := hi.trans hq
  have hr := p.hr
  have hL := p.hL
  have hd := sub_pos.mpr hq
  cases w <;> cases v <;> simp [sign, Sign.is, form, Form.atPt, point]
    <;> first | positivity | ring1 | (try linarith)


  case r.A => linarith only [show 0 < p.r * (1+p.i*p.L) by positivity]
  case r.G => linarith only [show 0 < (p.q-p.i) * (1+p.q*p.L+p.r*p.L) by positivity]
  case rs.C => linarith only [mul_pos hd hL]
  case ceg.S =>
    linarith only [show 0 < (p.q-p.i)*p.L*(p.L + (p.L+1)*(p.q*p.L+p.r*p.L)) by positivity]
  case ceg.A =>
    linarith only [show 0 < (1+p.q*p.L)*(1+p.i*p.L) by positivity]
  case ic.P => linarith only [show 0 < (p.r*(p.L+1)+1)*p.L by positivity]
  case ic.R => linarith only [show 0 < (p.r*(p.L+1)+1)*p.L by positivity]
  case ic.G => linarith only [show 0 < 1+p.q*p.L by positivity]

def test (w : Wall) (v : Corner) (s : Sign) : Bool := decide (sign w v = s)

theorem test_zero (p : Param) (w : Wall) (v : Corner) (h : test w v .zero) :
    (p.form w).atPt (p.point v) = 0 := by
  have hp := p.sign_correct w v
  rw [of_decide_eq_true h] at hp
  exact hp

def Form.rev (l : Form) : Form := ⟨-l.a,-l.b,-l.c,-l.d⟩

theorem Form.atRev (l : Form) (x : Space) : l.rev.atPt x = -l.atPt x := by
  simp only [rev, atPt]
  ring

def Param.cut (p : Param) (w : Wall) (positive : Bool) : Form :=
  if positive then p.form w else (p.form w).rev

def cutTest (w : Wall) (positive : Bool) (v : Corner) : Bool :=
  test w v (if positive then .pos else .neg)

theorem cut_pos (p : Param) (w : Wall) (v : Corner) (b : Bool) (h : cutTest w b v) :
    0 < (p.cut w b).atPt (p.point v) := by
  have hp := p.sign_correct w v
  rw [of_decide_eq_true h] at hp
  cases b
  · simp [Param.cut,Form.atRev]
    exact hp
  · exact hp

theorem cut_neg (p : Param) (w : Wall) (v : Corner) (b : Bool) (h : cutTest w (!b) v) :
    (p.cut w b).atPt (p.point v) < 0 := by
  have hp := p.sign_correct w v
  rw [of_decide_eq_true h] at hp
  cases b
  · simp [Param.cut,Form.atRev]
    exact hp
  · exact hp

theorem cut_zero (p : Param) (w : Wall) (v : Corner) (b : Bool) (h : test w v .zero) :
    (p.cut w b).atPt (p.point v) = 0 := by
  cases b <;> simp [Param.cut,Form.atRev,test_zero p w v h]

def sideTest (f g : Panel) (w : Wall) (b : Bool) : Prop :=
  (∀ v ∈ vertices f, if v ∈ vertices g then test w v .zero = true else cutTest w b v = true) ∧
  (∀ v ∈ vertices g, test w v .zero = true ∨ cutTest w (!b) v = true)

instance (f g : Panel) (w : Wall) (b : Bool) : Decidable (sideTest f g w b) := by
  unfold sideTest; infer_instance

theorem sideTests : ∀ f g : Panel, f ≠ g →
    (∃ w b, sideTest f g w b) ∨ (∃ w b, sideTest g f w b) := by
  decide

def edges (f : Panel) : List (Corner × Corner) := (vertices f).zip ((vertices f).rotate 1)

def rim (v : Corner) : Prop := v = P ∨ v = R ∨ v = S

instance (v : Corner) : Decidable (rim v) := by unfold rim; infer_instance

theorem rim_test : ∀ v, if rim v then test .bottom v .zero = true else
    cutTest .bottom true v = true := by decide

theorem Param.origin (p : Param) (v : Corner) :
    if rim v then (p.point v).2.2 = 0 else 0 < (p.point v).2.2 := by
  have s := rim_test v
  split_ifs with h
  · rw [ite_eq_left h] at s
    simpa [form, Form.atPt] using test_zero p .bottom v s
  · rw [ite_eq_right h] at s
    simpa [cut, form, Form.atPt] using cut_pos p .bottom v true s

theorem point_test : ∀ u v : Corner, u ≠ v →
    ∃ (w : Wall) (b : Bool), test w u .zero = true ∧ cutTest w b v = true := by
  decide

theorem Param.injective (p : Param) : Function.Injective p.point := by
  intro u v he
  by_contra h
  obtain ⟨w,b,hu,hv⟩ := point_test u v h
  exact (cut_pos p w v b hv).ne' (by rw [← he,cut_zero p w u b hu])

theorem Param.corner_iff (p : Param) (f : Panel) (v : Corner) :
    p.corners f (p.point v) ↔ v ∈ vertices f := by
  constructor
  · rintro ⟨u,hu,e⟩
    rwa [← p.injective e]
  · exact fun h => ⟨v,h,rfl⟩

theorem vertices_spec : ∀ f,
    (vertices f).Nodup ∧ ((vertices f).length = 3 ∨ (vertices f).length = 4) ∧
    (∀ e ∈ edges f, e.1 ≠ e.2 ∧ e.1 ∈ vertices f ∧ e.2 ∈ vertices f) := by
  decide

theorem wall_test : ∀ f : Panel, ∀ v ∈ vertices f, test f.wall v .zero = true := by
  decide

theorem wall_ne_test : ∀ f g : Panel, f ≠ g →
    ∃ v ∈ vertices f, ∃ b, cutTest g.wall b v = true := by
  decide

theorem Param.planar (p : Param) (f : Panel) {x : Space} (h : p.corners f x) :
    (p.form f.wall).atPt x = 0 := by
  rcases h with ⟨v,hv,rfl⟩
  exact test_zero p _ v (wall_test f v hv)

theorem Param.distinctPlanes (p : Param) (f g : Panel) (hne : f ≠ g) :
    ∃ x, p.corners f x ∧ (p.form g.wall).atPt x ≠ 0 := by
  obtain ⟨v,hv,b,hb⟩ := wall_ne_test f g hne
  refine ⟨p.point v,⟨v,hv,rfl⟩,?_⟩
  have pos := cut_pos p g.wall v b hb
  cases b
  · simp [cut, Form.atRev] at pos; exact pos.ne
  · exact pos.ne'

theorem Param.nontrivial (p : Param) (f : Panel) :
    ∃ x, (p.form f.wall).atPt x ≠ 0 := by
  have h : ∀ g : Panel, ∃ h : Panel, h ≠ g := by decide
  obtain ⟨g,hg⟩ := h f
  obtain ⟨x,_,hx⟩ := p.distinctPlanes g f hg
  exact ⟨x,hx⟩

theorem edge_test : ∀ f : Panel, ∀ e ∈ edges f, ∃ w b, test w e.1 .zero = true ∧
    test w e.2 .zero = true ∧
    ∀ v ∈ vertices f, v ≠ e.1 → v ≠ e.2 → cutTest w b v = true := by
  decide

theorem Param.support (p : Param) (f : Panel) (e : Corner × Corner) (he : e ∈ edges f) :
    ∃ l : Form, l.atPt (p.point e.1) = 0 ∧ l.atPt (p.point e.2) = 0 ∧
      ∀ x, p.corners f x → x ≠ p.point e.1 → x ≠ p.point e.2 → 0 < l.atPt x := by
  obtain ⟨w,b,h₁,h₂,h⟩ := edge_test f e he
  refine ⟨p.cut w b,cut_zero p w _ b h₁,cut_zero p w _ b h₂,?_⟩
  rintro _ ⟨v,hv,rfl⟩ ha hb
  exact cut_pos p w v b (h v hv (ha ∘ congrArg p.point) (hb ∘ congrArg p.point))

def Separated (s t : Space → Prop) : Prop :=
  ∃ l : Form, (∀ x, s x → 0 ≤ l.atPt x ∧ (l.atPt x = 0 → t x)) ∧
    ∀ x, t x → l.atPt x ≤ 0

theorem Param.separates (p : Param) (f g : Panel) (w : Wall) (b : Bool) (h : sideTest f g w b) :
    Separated (p.corners f) (p.corners g) := by
  refine ⟨p.cut w b,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    have sg := h.1 v hv
    split at sg
    · exact ⟨(cut_zero p w _ b sg).ge,fun _ => ⟨v,by assumption,rfl⟩⟩
    · have pos := cut_pos p w v b sg
      exact ⟨pos.le,fun he => (pos.ne' he).elim⟩
  · rintro _ ⟨v,hv,rfl⟩
    rcases h.2 v hv with hz|hn
    · exact (cut_zero p w _ b hz).le
    · exact (cut_neg p w v b hn).le

theorem Param.proper (p : Param) (f g : Panel) (hne : f ≠ g) :
    Separated (p.corners f) (p.corners g) ∨ Separated (p.corners g) (p.corners f) := by
  rcases sideTests f g hne with ⟨w,b,h⟩|⟨w,b,h⟩
  · exact Or.inl (p.separates f g w b h)
  · exact Or.inr (p.separates g f w b h)


def border (a b : Corner) : Prop :=
  (a = P ∧ b = R) ∨ (a = R ∧ b = S) ∨ (a = S ∧ b = P)

instance (a b : Corner) : Decidable (border a b) := by unfold border; infer_instance

def darts (a b : Corner) : Prop := ∃ f, (a,b) ∈ edges f

instance (a b : Corner) : Decidable (darts a b) := by unfold darts; infer_instance

theorem oriented : ∀ a b, darts a b → (darts b a ↔ ¬ border a b) := by decide

theorem oriented_unique : ∀ f g : Panel, ∀ e ∈ edges f, e ∈ edges g → f = g := by decide

theorem boundary_spec : ∀ a b, rim a → rim b → (darts a b ↔ border a b) := by decide

set_option synthInstance.maxSize 512 in
theorem proper_edges : ∀ f g : Panel, f ≠ g → ∀ a b : Corner, a ≠ b →
    a ∈ vertices f → a ∈ vertices g → b ∈ vertices f → b ∈ vertices g →
    ((a,b) ∈ edges f ∧ (b,a) ∈ edges g) ∨ ((b,a) ∈ edges f ∧ (a,b) ∈ edges g) := by
  decide

def link : Corner → List Corner
  | P => [S,A,R]
  | R => [P,C,E,S]
  | S => [R,G,P]
  | A => [C,P,G,C]
  | C => [R,A,G,E,R]
  | E => [R,C,G,R]
  | G => [S,E,C,A,S]

def transitions (v : Corner) : List (Corner × Corner) := (link v).zip (link v).tail

theorem links : ∀ v a b, (a,b) ∈ transitions v ↔
    ∃ f : Panel, (a,v) ∈ edges f ∧ (v,b) ∈ edges f := by
  decide

theorem links_spec : ∀ v, (link v).dropLast.Nodup ∧
    (if rim v then (link v).Nodup else (link v).head? = (link v).getLast?) ∧
    ∀ u, u ∈ link v ↔ darts v u ∨ darts u v := by
  decide

theorem panels_cover : ∀ v : Corner, ∃ f, v ∈ vertices f := by decide

def pair : Panel → Corner × Corner
  | pr => (A,C)
  | r => (C,E)
  | rs => (E,G)
  | sp => (G,A)
  | acg => (A,C)
  | ceg => (C,E)

theorem pair_spec : ∀ f, (pair f).1 ∈ vertices f ∧ (pair f).2 ∈ vertices f ∧
    ¬ rim (pair f).1 ∧ ¬ rim (pair f).2 ∧
    ∀ v ∈ vertices f, rim v → ∀ u ∈ vertices f, ¬ rim u → u = (pair f).1 ∨ u = (pair f).2 := by
  decide

theorem linear_count (n : ℕ) :
    (2*n + 6) + (4*n + 8) * Fintype.card Panel = 26*n + 54 ∧
    (4*n + 8) - (2*n + 6) = 2*n + 2 := by
  rw [panel_count]
  omega

end

end Flare.Sections
