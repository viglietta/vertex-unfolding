import VertexDecision.UniversalRampLaunch
import VertexDecision.OrientedWings

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Branches Flare Outline DiskSection Cap.Links WallLine
open scoped Classical
section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option Elab.async false

variable {F : Strip} {C : WallLine.Frame} {d α h r ε B t : ℝ} {a y x : V2}


private theorem tiny {G : V3 → V2} (c : WallLine.Copy C d F G)
    (p : 0 < ε) (h : sq2 (C.p-C.plan a) < ε^2)
    (k : sq2 (C.q-C.plan y) < ε^2) :
    |F.width*a.1| < ε ∧ |F.width*(1-y.1)| < ε := by
  have swap (x y : V2) : sq2 (x-y) = sq2 (y-x) := by simp [sq2,dot2]; ring
  rw [swap,(C.size a).1] at h
  rw [swap,(C.size y).2] at k
  have sp : 0 ≤ sq2 C.speed := by exact Plane.sq_nonneg _
  have up : F.width^2 ≤ sq2 C.span :=
    (pow_le_pow_left₀ F.pos.le c.width 2).trans_eq (Real.sq_sqrt (Plane.sq_nonneg _))
  have help (x t : ℝ) (j : sq2 C.span*x^2+sq2 C.speed*t^2 < ε^2) :
      |F.width*x| < ε := by
    rw [← sq_lt_sq₀ (abs_nonneg _) p.le,sq_abs,mul_pow]
    exact (mul_le_mul_of_nonneg_right up (sq_nonneg x)).trans_lt
      ((le_add_of_nonneg_right (mul_nonneg sp (sq_nonneg t))).trans_lt j)
  exact ⟨help _ _ h,help _ _ k⟩

def diagonal (i : Bool) (o v : V2) := Prod.swap (spread i o.swap v)

theorem diagonal_zero (i : Bool) (o : V2) : diagonal i o 0 = o := by
  simp only [diagonal,spread_zero,Prod.swap_swap]

theorem diagonal_rigid (i : Bool) (o x y : V2) :
    sq2 (diagonal i o x-diagonal i o y) = sq2 (x-y) := by
  have eq (p q : V2) : sq2 (p.swap-q.swap) = sq2 (p-q) := by simp [sq2,dot2,add_comm]
  exact (eq _ _).trans (spread_distance _ _ _ _)

theorem diagonal_order (i : Bool) (o x y z : V2) :
    Cell.turn (diagonal i o x) (diagonal i o y) (diagonal i o z) = Cell.turn x y z := by
  have e (p q r : V2) : Cell.turn p.swap q.swap r.swap = - Cell.turn p q r := by
    simp [Cell.turn,Plane.det]
  rw [diagonal,diagonal,diagonal,e,spread_turn,neg_neg]

private theorem small_shift (k : F.Stable α h r ε) (b : ε ≤ 1/16)
    (p : |F.width*a.1| < ε) (q : |F.width*(1-y.1)| < ε)
    (e : 0 ≤ a.2-y.2) :
    |(F.map y-F.map a).1-F.width| ≤ 2*ε+(a.2-y.2)/16 := by
  have eq : (F.map y-F.map a).1-F.width =
      -(F.width*a.1+F.width*(1-y.1)) + F.shift*(y.2-a.2) := by
    simp [Strip.map]; ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul,abs_sub_comm y.2 a.2,abs_of_nonneg e]
  have m := mul_le_mul_of_nonneg_right (k.slip.le.trans b) e
  linarith only [m,p,q,abs_add_le (F.width*a.1) (F.width*(1-y.1))]

theorem side_estimate {G : V3 → V2} (c : WallLine.Copy C d F G)
    (g : WallLine.Safe C d α h r ε) (k : F.Stable α h r ε)
    (l : sq2 (C.p-C.plan a) < ε^2) (m : sq2 (C.q-C.plan y) < ε^2)
    (u : 0 ≤ a.2-y.2) (tall : 8*(t+1) ≤ B) (tp : 0 < t)
    (size : sq2 (F.map y-F.map a) ≤ 2*t^2) :
    F.width ≤ B/2 ∧ (4*ε < a.2-y.2 → ∀ o : V2,
      (diagonal false o (F.map y-F.map a)).1 < o.1+t ∧
      (diagonal false o (F.map y-F.map a)).2 < o.2) := by
  let v := F.map y-F.map a
  obtain ⟨p,q⟩ := tiny c g.pos l m
  have span := abs_le.mp (small_shift k g.near p q u)
  have shift : v.2 ≤ -(a.2-y.2) := by
    simp only [v,Prod.snd_sub,Strip.map]
    linarith only [mul_le_mul_of_nonneg_right F.high u]
  have bound : v.1*v.1 + v.2*v.2 ≤ 2*t^2 := size
  have up : v.1 ≤ t*Real.sqrt 2 := by
    have t' : 0 ≤ t*Real.sqrt 2 := by positivity
    have z : v.1^2 ≤ (t*Real.sqrt 2)^2 := by
      rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      linarith only [bound,sq_nonneg v.2]
    exact le_of_sq_le_sq z t'
  constructor
  · have ysmall : -2*t ≤ v.2 := by nlinarith only [tp,bound,sq_nonneg v.1]
    have xsmall : v.1 ≤ 2*t := by nlinarith only [tp,bound,sq_nonneg v.2]
    change -(2*ε+(a.2-y.2)/16) ≤ v.1-F.width ∧ _ at span
    linarith only [g.near,tall,shift,ysmall,xsmall,span.1,tp]
  intro hz o
  have pos : 0 < Real.sqrt 2 := by positivity
  have low : v.1-v.2 > 0 := by
    change -(2*ε+(a.2-y.2)/16) ≤ v.1-F.width ∧ _ at span
    linarith only [hz,shift,span.1,F.pos,g.pos]
  change (diagonal false o v).1 < _ ∧ (diagonal false o v).2 < _
  norm_num [diagonal,spread,polarity]
  constructor
  · rw [div_lt_iff₀ pos]
    linarith only [up,shift,hz,g.pos]
  · exact div_neg_of_neg_of_pos (by linarith only [low]) pos

end
end VertexDecision.Cap.Pins.StripCore
