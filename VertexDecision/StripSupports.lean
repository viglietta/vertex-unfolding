import VertexDecision.MetricWall
import VertexDecision.SlotStrict

noncomputable section
namespace VertexDecision.Cap.WallLine
open Flare Plane Cell

def polarity (b : Bool) : ℝ := if b then 1 else -1

theorem unit (b : Bool) : |polarity b| = 1 := by cases b <;> norm_num [polarity]

theorem sign_sq (b : Bool) : polarity b ^ 2 = 1 := by cases b <;> norm_num [polarity]

def Rail (a : V2) (α : ℝ) :=
  0 < a.2 ∧ -α*a.2 ≤ a.1 ∧ a.1 ≤ 1+α*a.2

theorem Foot.rail {a : V2} {α : ℝ} (g : Foot α a) : Rail a α := by
  refine ⟨g.1,?_⟩
  rcases g.2 with l|r
  · unfold Inside at l
    constructor <;> linarith [neg_le_abs a.1,le_abs_self a.1,abs_nonneg a.1]
  · constructor <;> linarith [neg_le_abs (1-a.1),le_abs_self (1-a.1),abs_nonneg (1-a.1)]

def Lip (α h r : ℝ) (x : V2) :=
  x = (0,0) ∨ x = (1,0) ∨ ∃ t, Cut α h t ∧ x = bend h r t

def Profile (α h r : ℝ) (x : V2) := Rail x α ∨ Lip α h r x

namespace Strip
variable {F : Strip} {α h r ε β t u : ℝ} {x y : V2}

structure Stable (F : Strip) (α h r ε : ℝ) : Prop where
  small : Small α h r
  slip : |F.shift| < ε
  slope : α*F.width < 3*ε
  tiny : 4*h < F.width

def axis (b : Bool) (β : ℝ) : V2 := (polarity b,-β)

def pitch (F : Strip) (b : Bool) (β : ℝ) := β*F.depth-polarity b*F.shift

theorem evaluate (F : Strip) (b : Bool) (β : ℝ) (x : V2) :
    dot2 (axis b β) (F.map x) = polarity b * F.width*x.1 - F.pitch b β*x.2 := by
  simp [axis,map,dot2,pitch]; ring

theorem Stable.range (g : F.Stable α h r ε) (b : Bool) (p : 8*ε ≤ β) (q : β ≤ 1) :
    α*F.width < F.pitch b β ∧ F.pitch b β < 3 := by
  have e : 0 < ε := lt_of_le_of_lt (abs_nonneg _) g.slip
  have k : |polarity b*F.shift| < ε := by rw [abs_mul,unit,one_mul]; exact g.slip
  unfold pitch
  obtain ⟨l,t⟩ := abs_lt.mp k
  have v := mul_le_mul_of_nonneg_left F.high (by linarith : 0 ≤ β)
  have w := mul_le_mul_of_nonneg_left F.low (by linarith : 0 ≤ β)
  constructor <;> linarith [g.slope]

private theorem lipschitz (s : Small α h r) (k : Cut α h t) (j : Cut α h u) :
    bulge r t - bulge r u ≤ |t-u| := by
  obtain ⟨a,b⟩ := k.range s
  obtain ⟨c,d⟩ := j.range s
  have e : |r*(1-t-u)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg s.weak]
    exact (mul_le_of_le_one_left (abs_nonneg _) s.mild).trans (abs_le.mpr ⟨by linarith,by linarith⟩)
  have f : bulge r t - bulge r u = r*(1-t-u)*(t-u) := by unfold bulge; ring
  rw [f]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) e)

theorem Stable.support (g : F.Stable α h r ε) (b : Bool) (p : 8*ε ≤ β) (q : β ≤ 1)
    (m : Profile α h r x) :
    dot2 (axis b β) (F.map x) ≤ dot2 (axis b β) (F.map (slotPoint b b α h r)) := by
  let u := tick b b α h
  have v : Cut α h u := g.small.shifts b b
  obtain ⟨l,k⟩ := g.range b p q
  have e := g.small.rate
  have a := g.small.rise
  have w := F.pos
  have z : 0 < F.pitch b β := (mul_pos e w).trans l
  have i := v.range g.small
  have d := (bulge_size g.small.weak g.small.mild i.1 i.2).1
  rw [evaluate,evaluate]
  change _ ≤ polarity b*F.width*u - F.pitch b β*(-h*bulge r u)
  rcases m with foot|lip
  · obtain ⟨f,y,r⟩ := foot
    have n := mul_le_mul_of_nonneg_left d (mul_pos z a).le
    have o := mul_lt_mul_of_pos_right l f
    have c := mul_lt_mul_of_pos_right l a
    cases b <;> simp only [u,tick,polarity,Bool.false_eq_true,ite_false,ite_true] at *
    all_goals linarith [mul_le_mul_of_nonneg_left y w.le,mul_le_mul_of_nonneg_left r w.le]
  rcases lip with rfl|rfl|⟨t,j,rfl⟩
  · have n := mul_le_mul_of_nonneg_left d (mul_pos z a).le
    have c := mul_lt_mul_of_pos_right l a
    cases b <;> simp only [u,tick,polarity,Bool.false_eq_true,ite_false,ite_true] at *
    all_goals linarith
  · have n := mul_le_mul_of_nonneg_left d (mul_pos z a).le
    have c := mul_lt_mul_of_pos_right l a
    cases b <;> simp only [u,tick,polarity,Bool.false_eq_true,ite_false,ite_true] at *
    all_goals linarith
  · have eq : polarity b*(u-t) = |t-u| := by
      cases b
      · have c : u ≤ t := j.1
        rw [abs_of_nonneg (sub_nonneg.mpr c)]
        norm_num [polarity]
      · have c : t ≤ u := j.2
        rw [abs_of_nonpos (sub_nonpos.mpr c)]
        norm_num [polarity]
    have bound : F.pitch b β*h ≤ F.width := by
      linarith [mul_lt_mul_of_pos_right k a,g.tiny]
    have n := mul_le_mul_of_nonneg_left (lipschitz g.small j v) (mul_pos z a).le
    have m := mul_le_mul_of_nonneg_right bound (abs_nonneg (t-u))
    rw [← eq] at n m
    simp only [bend]
    linarith

end Strip
end VertexDecision.Cap.WallLine
