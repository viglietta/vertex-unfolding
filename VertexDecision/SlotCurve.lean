import VertexDecision.WallMount

noncomputable section
namespace VertexDecision.Cap

namespace Outline
open Flare

variable {V T P : Type} (L : Outline V T P) (special : P) (low : V → V2)

def Spread (mouth : Bool → P → Bool → V2) := ∀ w, ∃ n : V2,
  (0 < dot2 n (low (L.base (turn (L.wall w))) - low (L.base (L.wall w)))) ∧
  (∀ b p i, host special b p = w → 0 < dot2 n (mouth b p i - low (L.base (L.wall w)))) ∧
  (∀ j, L.succ j = w → dot2 n (low (L.base (L.wall j)) - low (L.base (L.wall w))) < 0 ∧
    ∀ b p i, host special b p = j → dot2 n (mouth b p i - low (L.base (L.wall w))) < 0)

end Outline

namespace WallLine
open Flare Plane Cell Filter _root_.Topology

def tick (b i : Bool) (α h : ℝ) :=
  if b then 1 - (if i then α*h else α*h+(α*h)^2) else (if i then α*h+(α*h)^2 else α*h)

def bulge (r t : ℝ) := 1+r*t*(1-t)

def bend (h r t : ℝ) : V2 := (t,-h*bulge r t)

def slotPoint (b i : Bool) (α h r : ℝ) := bend h r (tick b i α h)

structure Small (α h r : ℝ) : Prop where
  rate : 0 < α
  rise : 0 < h
  close : 4*α*h < 1
  weak : 0 ≤ r
  mild : r ≤ 1

variable {α h r : ℝ} {x y z : ℝ} {a : V2}

theorem tick_zero (b i : Bool) (α : ℝ) : tick b i α 0 = if b then 1 else 0 := by
  cases b <;> cases i <;> simp [tick]

theorem initial (b i : Bool) (α r : ℝ) : slotPoint b i α 0 r = (if b then 1 else 0,0) := by
  simp [slotPoint,bend,tick_zero]

theorem smooth (b i : Bool) (α r : ℝ) : Continuous (fun h => slotPoint b i α h r) := by
  cases b <;> cases i <;> simp only [slotPoint,bend,bulge,tick,Bool.false_eq_true,
    ite_false,ite_true] <;> fun_prop

theorem Small.thin (s : Small α h r) : 0 < (α*h)^2 ∧ (α*h)^2 < α*h := by
  have m := mul_pos s.rate s.rise
  have q : α*h < 1 := by linarith only [s.close]
  exact ⟨pow_pos m _,by nlinarith only [mul_lt_mul_of_pos_left q m]⟩

theorem Small.shifts (s : Small α h r) (b i : Bool) :
    α*h ≤ tick b i α h ∧ tick b i α h ≤ 1-α*h := by
  have m := mul_pos s.rate s.rise
  cases b <;> cases i <;> simp only [tick,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> linarith only [s.close,m,s.thin.1,s.thin.2]

theorem Small.inner (s : Small α h r) (b i : Bool) :
    0 < tick b i α h ∧ tick b i α h < 1 := by
  have k := s.shifts b i
  have m := mul_pos s.rate s.rise
  exact ⟨m.trans_le k.1, k.2.trans_lt (sub_lt_self _ m)⟩

theorem Small.ordered (s : Small α h r) (b : Bool) :
    tick b false α h < tick b true α h := by
  cases b <;> simp [tick] <;> linarith only [s.thin.1]

theorem Small.middle (s : Small α h r) : tick false true α h < tick true false α h := by
  simp [tick]
  linarith only [s.close,s.thin.2]

theorem bulge_size (u : 0 ≤ r) (v : r ≤ 1) (x0 : 0 < x) (x1 : x < 1) :
    1 ≤ bulge r x ∧ bulge r x ≤ 2 := by
  have q := sub_pos.mpr x1
  have t := mul_nonneg (mul_nonneg u x0.le) q.le
  have f : r*x ≤ 1 := (mul_le_of_le_one_left x0.le v).trans x1.le
  have e : r*x*(1-x) ≤ 1 := (mul_le_of_le_one_left q.le f).trans (sub_le_self 1 x0.le)
  unfold bulge
  constructor <;> linarith

theorem above (u : 0 < h) (v : 0 ≤ r) (x0 : 0 < x) (x1 : x < 1) : (bend h r x).2 < 0 :=
  mul_neg_of_neg_of_pos (neg_lt_zero.mpr u)
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg v x0.le) (sub_nonneg.mpr x1.le)))

theorem chord (h r x y : ℝ) (a : V2) :
    Cell.turn (bend h r x) (bend h r y) a =
      (y-x)*(a.2+h*(1+r*(x*y+(1-x-y)*a.1))) := by
  simp [Cell.turn,det,bend,bulge]
  ring

theorem between_low (u : 0 < h) (v : 0 ≤ r) (x0 : 0 < x) (xy : x < y) (y1 : y < 1)
    (a0 : 0 ≤ a.1) (a1 : a.1 ≤ 1) (a2 : 0 ≤ a.2) :
    0 < Cell.turn (bend h r x) (bend h r y) a := by
  rw [chord]
  have k : 0 ≤ x*y+(1-x-y)*a.1 := by
    have e : x*y+(1-x-y)*a.1 = x*y*(1-a.1)+(1-x)*(1-y)*a.1 := by ring
    rw [e]
    exact add_nonneg (mul_nonneg (mul_pos x0 (x0.trans xy)).le (sub_nonneg.mpr a1))
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr (xy.trans y1).le) (sub_nonneg.mpr y1.le)) a0)
  exact mul_pos (sub_pos.mpr xy) (add_pos_of_nonneg_of_pos a2
    (mul_pos u (add_pos_of_pos_of_nonneg one_pos (mul_nonneg v k))))

theorem bulging (u : 0 < h) (v : 0 < r) (xy : x < y) (q : z < x ∨ y < z) :
    0 < Cell.turn (bend h r x) (bend h r y) (bend h r z) := by
  have e : Cell.turn (bend h r x) (bend h r y) (bend h r z) =
      (y-x)*h*r*((z-x)*(z-y)) := by
    rw [chord]
    simp [bend,bulge]
    ring
  rw [e]
  apply mul_pos (mul_pos (mul_pos (sub_pos.mpr xy) u) v)
  rcases q with w|w
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr w) (sub_neg.mpr (w.trans xy))
  · exact mul_pos (sub_pos.mpr (xy.trans w)) (sub_pos.mpr w)

theorem enter_hub (u : 0 < h) (v : 0 ≤ r) (x0 : 0 < x) (x1 : x < 1)
    (a0 : 0 ≤ a.1) (a2 : 0 < a.2) :
    0 < Cell.turn (0,0) (bend h r x) a := by
  have k := above u v x0 x1
  change 0 < (x-0)*(a.2-0) - ((bend h r x).2-0)*(a.1-0)
  simp only [sub_zero]
  exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg k.le a0) (mul_pos x0 a2))

theorem leave_hub (u : 0 < h) (v : 0 ≤ r) (x0 : 0 < x) (x1 : x < 1)
    (a1 : a.1 ≤ 1) (a2 : 0 < a.2) :
    0 < Cell.turn (bend h r x) (1,0) a := by
  have k := above u v x0 x1
  have e : Cell.turn (bend h r x) (1,0) a = (1-x)*a.2 - (bend h r x).2*(1-a.1) := by
    simp [Cell.turn,det,bend]; ring
  rw [e]
  exact sub_pos.mpr (lt_of_le_of_lt
    (mul_nonpos_of_nonpos_of_nonneg k.le (sub_nonneg.mpr a1)) (mul_pos (sub_pos.mpr x1) a2))

end WallLine
end VertexDecision.Cap
