import VertexDecision.Branches

noncomputable section
namespace VertexDecision.SectorOrder
open Flare Branches
open Flare.Plane

def CCW (u v w : V2) : Prop :=
  (0 < det u v ∧ 0 < det v w) ∨
  (0 < det v w ∧ 0 < det w u) ∨
  (0 < det w u ∧ 0 < det u v)

variable {u v w : V2}

theorem CCW.next (h : CCW u v w) : CCW v w u := by
  rcases h with h|h|h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem CCW.asymm (h : CCW u v w) : ¬CCW u w v := by
  intro t
  have rev (a b : V2) : det a b = - det b a := by unfold det; ring
  unfold CCW at t
  rw [rev u w, rev w v, rev v u] at t
  rcases h with h|h|h <;> rcases t with t|t|t <;> linarith

theorem CCW.turn (h : CCW u v w) (R : Turn) :
    CCW (R.act u) (R.act v) (R.act w) := by
  have e (a b : V2) : det (R.act a) (R.act b) = det a b := by
    simp only [det,Turn.act]
    linear_combination (a.1*b.2-a.2*b.1)*R.unit
  simpa only [CCW,e] using h

theorem CCW.move {x y z p : V2} (h : CCW (x-p) (y-p) (z-p))
    (R : Turn) (o t : V2) :
    CCW ((R.move o x+t)-(R.move o p+t)) ((R.move o y+t)-(R.move o p+t))
      ((R.move o z+t)-(R.move o p+t)) := by
  simpa only [add_sub_add_right_eq_sub,Turn.diff] using h.turn R

private theorem coef (a b : V2) (ha : sq2 a = 1) (hb : sq2 b = 1) :
    0 ≤ 1 - dot2 a b := by
  unfold sq2 dot2 at *
  linarith only [ha,hb,sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]

private theorem strict_coef (a b : V2) (ha : sq2 a = 1) (hb : sq2 b = 1)
    (ab : 0 < det a b) : 0 < 1 - dot2 a b := by
  refine lt_of_le_of_ne (coef a b ha hb) ?_
  intro e
  have g : (dot2 a b)^2 + (det a b)^2 = sq2 a * sq2 b := by
    unfold sq2 dot2 det
    ring
  rw [ha,hb,show dot2 a b = 1 by linarith only [e]] at g
  linarith only [g,pow_pos ab 2]

private theorem expand (a b c : V2) (hb : sq2 b = 1) :
    det a b + det b c + det c a =
      det a b * (1-dot2 b c) + det b c * (1-dot2 a b) := by
  unfold sq2 dot2 at hb
  unfold det dot2
  linear_combination (a.1*c.2-a.2*c.1)*hb

theorem unit_iff (hu : sq2 u = 1) (hv : sq2 v = 1) (hw : sq2 w = 1) :
    CCW u v w ↔ 0 < det (v-u) (w-u) := by
  have e : det (v-u) (w-u) = det u v + det v w + det w u := by
    simp only [det,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [e]
  have pos (a b c : V2) (ha : sq2 a = 1) (hb : sq2 b = 1) (hc : sq2 c = 1)
      (h : 0 < det a b ∧ 0 < det b c) : 0 < det a b + det b c + det c a := by
    rw [expand a b c hb]
    exact add_pos (mul_pos h.1 (strict_coef b c hb hc h.2))
      (mul_pos h.2 (strict_coef a b ha hb h.1))
  have neg (a b c : V2) (ha : sq2 a = 1) (hb : sq2 b = 1) (hc : sq2 c = 1)
      (h : det a b ≤ 0) (k : det b c ≤ 0) : det a b + det b c + det c a ≤ 0 := by
    rw [expand a b c hb]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg h (coef b c hb hc))
      (mul_nonpos_of_nonpos_of_nonneg k (coef a b ha hb))
  constructor
  · rintro (h|h|h)
    · exact pos u v w hu hv hw h
    · linarith only [pos v w u hv hw hu h]
    · linarith only [pos w u v hw hu hv h]
  · intro h
    rcases lt_or_ge 0 (det u v) with a|a <;> rcases lt_or_ge 0 (det v w) with b|b
    · exact .inl ⟨a,b⟩
    · exact .inr (.inr ⟨lt_of_not_ge (fun c => by linarith only [h,neg v w u hv hw hu b c]),a⟩)
    · exact .inr (.inl ⟨b,lt_of_not_ge (fun c => by linarith only [h,neg w u v hw hu hv c a])⟩)
    · exact False.elim (h.not_ge (neg u v w hu hv hw a b))

end VertexDecision.SectorOrder
