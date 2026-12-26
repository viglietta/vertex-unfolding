import VertexDecision.Tetra

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections

def seats : Fin 6 → List Knot
  | 0 => [.inl 0,.inl 2,.inr 0,.inr 1,.inr 2]
  | 1 => [.inl 0,.inl 1,.inr 1,.inr 3]
  | 2 => [.inl 1,.inl 2,.inr 2,.inr 3,.inr 4]
  | 3 => [.inr 0,.inr 1,.inr 3,.inr 4]
  | 4 => [.inr 0,.inr 2,.inr 4]
  | 5 => [.inl 0,.inl 1,.inl 2]

def ray (m : Row) (i : Fin 3) : Knot :=
  match m,i with
  | 0,0 => .inr 1
  | 0,1 => .inr 2
  | 0,2 => .inr 4
  | 1,0 => .inl 0
  | 1,1 => .inr 3
  | 1,2 => .inr 0
  | 2,0 => .inl 2
  | 2,1 => .inr 0
  | 2,2 => .inr 4
  | 3,0 => .inl 1
  | 3,1 => .inr 1
  | 3,2 => .inr 4
  | 4,0 => .inr 3
  | 4,1 => .inr 2
  | 4,2 => .inr 0

def opposite (m : Row) (i : Fin 3) : Fin 6 :=
  match m,i with
  | 0,0 | 2,0 | 4,0 => 4
  | 0,1 | 1,0 | 3,0 | 4,1 => 3
  | 0,2 | 1,1 | 2,2 => 0
  | 1,2 | 3,2 => 1
  | 2,1 | 3,1 | 4,2 => 2

theorem lost : ∀ m i, ray m i ∉ seats (opposite m i) := by decide
theorem kept : ∀ m i j, i ≠ j → ray m j ∈ seats (opposite m i) := by decide
theorem station : ∀ m i, .inr m ∈ seats (opposite m i) := by decide
theorem single : ∀ m k, (∀ i, k ∈ seats (opposite m i)) → k = .inr m := by decide

namespace Frame
variable (f : Frame) (t : Cuts)

@[simp] theorem firstA : (f.firstCut t).atPt f.A = 1/t.u.val - 1 := by simp [firstCut]
@[simp] theorem firstB : (f.firstCut t).atPt f.B = 1/t.v.val - 1 := by simp [firstCut]
@[simp] theorem firstC : (f.firstCut t).atPt f.C = 1/t.w.val - 1 := by simp [firstCut]
@[simp] theorem firstD : (f.firstCut t).atPt f.D = -1 := by simp [firstCut]
@[simp] theorem firstU : (f.firstCut t).atPt (f.U t) = 0 := by
  simp [U,mix_eval]
  have e := t.u.lo.ne'
  field_simp
  ring
@[simp] theorem firstV : (f.firstCut t).atPt (f.V t) = 0 := by
  simp [V,mix_eval]
  have e := t.v.lo.ne'
  field_simp
  ring
@[simp] theorem firstW : (f.firstCut t).atPt (f.W t) = 0 := by
  simp [W,mix_eval]
  have e := t.w.lo.ne'
  field_simp
  ring

private theorem gt (a b : Depth) : 1 < 1/(a.val * b.val) := by
  have h : a.val*b.val < a.val*1 := mul_lt_mul_of_pos_left b.hi a.lo
  rw [mul_one] at h
  exact (one_lt_div (mul_pos a.lo b.lo)).mpr (h.trans a.hi)

theorem lastA : 0 < (f.lastCut t).atPt f.A := by
  simp only [lastCut,total_eval,ratio_eval,alphaA,betaA,firstA,zero_div]
  have num := sub_pos.mpr t.u.inv
  have den := mul_pos (sub_pos.mpr t.w.inv) t.z.lo
  linarith only [div_pos num den,gt t.u t.x]

theorem lastB : 0 < (f.lastCut t).atPt f.B := by
  simp only [lastCut,total_eval,ratio_eval,alphaB,betaB,firstB,zero_div]
  have num := sub_pos.mpr t.v.inv
  have den := mul_pos (sub_pos.mpr t.w.inv) t.z.lo
  linarith only [div_pos num den,gt t.v t.y]

@[simp] theorem lastC : (f.lastCut t).atPt f.C = 1/t.z.val - 1 := by
  have h := (sub_pos.mpr t.w.inv).ne'
  simp only [lastCut,total_eval,ratio_eval,firstC,alphaC,betaC,zero_div,zero_add]
  field_simp

@[simp] theorem lastU : (f.lastCut t).atPt (f.U t) = 1/t.x.val - 1 := by
  simp only [lastCut,total_eval,ratio_eval,firstU,zero_div]
  simp [U,mix_eval]
  have e := t.u.lo.ne'
  field_simp

@[simp] theorem lastV : (f.lastCut t).atPt (f.V t) = 1/t.y.val - 1 := by
  simp only [lastCut,total_eval,ratio_eval,firstV,zero_div]
  simp [V,mix_eval]
  have e := t.v.lo.ne'
  field_simp

@[simp] theorem lastW : (f.lastCut t).atPt (f.W t) = -1 := by
  simp only [lastCut,total_eval,ratio_eval,firstW,zero_div]
  simp [W,mix_eval]

private theorem vanish (a : Depth) : (1-a.val)*(-1) + a.val*(1/a.val-1) = 0 := by
  have h := a.lo.ne'
  field_simp
  ring

theorem lastX : (f.lastCut t).atPt (f.X t) = 0 := by
  rw [X,mix_eval,lastW,lastU]
  exact vanish _

theorem lastY : (f.lastCut t).atPt (f.Y t) = 0 := by
  rw [Y,mix_eval,lastW,lastV]
  exact vanish _

theorem lastZ : (f.lastCut t).atPt (f.Z t) = 0 := by
  rw [Z,mix_eval,lastW,lastC]
  exact vanish _

def Fits (l : Form) (p : V3) (b : Prop) := (b → l.atPt p = 0) ∧ (¬b → 0 < l.atPt p)

private theorem present (l : Form) (x : V3) (p : Prop) (h : p) (e : l.atPt x = 0) : Fits l x p :=
  ⟨fun _ => e,fun ne => (ne h).elim⟩

private theorem absent (l : Form) (x : V3) (p : Prop) (h : ¬p) (e : 0 < l.atPt x) : Fits l x p :=
  ⟨fun ne => (h ne).elim,fun _ => e⟩

private theorem knots : ∀ k : Knot, k = .inl 0 ∨ k = .inl 1 ∨ k = .inl 2 ∨
      k = .inr 0 ∨ k = .inr 1 ∨ k = .inr 2 ∨ k = .inr 3 ∨ k = .inr 4 := by decide

private theorem sig0 (k : Knot) :
    Fits (f.wall t 0) (f.raw t k) (k ∈ seats 0) := by
  rcases knots k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  refine present (f.beta) (f.A) _ (by decide) ?_
  rotate_left
  refine absent (f.beta) (f.B) _ (by decide) ?_
  rotate_left
  refine present (f.beta) (f.C) _ (by decide) ?_
  rotate_left
  refine present (f.beta) (f.X t) _ (by decide) ?_
  rotate_left
  refine present (f.beta) (f.U t) _ (by decide) ?_
  rotate_left
  refine present (f.beta) (f.Z t) _ (by decide) ?_
  rotate_left
  refine absent (f.beta) (f.V t) _ (by decide) ?_
  rotate_left
  refine absent (f.beta) (f.Y t) _ (by decide) ?_
  rotate_left
  all_goals
    have h₁ := t.u.lo
    have h₂ := t.v.lo
    have h₃ := t.w.lo
    have h₄ := t.x.lo
    have h₅ := t.y.lo
    have h₆ := t.z.lo
    have k₁ := t.u.rest
    have k₂ := t.v.rest
    have k₃ := t.w.rest
    have k₄ := t.x.rest
    have k₅ := t.y.rest
    have k₆ := t.z.rest
    simp [X,Y,Z,U,V,W,mix_eval]
  all_goals positivity

private theorem sig1 (k : Knot) :
    Fits (f.wall t 1) (f.raw t k) (k ∈ seats 1) := by
  rcases knots k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  refine present (f.gamma) (f.A) _ (by decide) ?_
  rotate_left
  refine present (f.gamma) (f.B) _ (by decide) ?_
  rotate_left
  refine absent (f.gamma) (f.C) _ (by decide) ?_
  rotate_left
  refine absent (f.gamma) (f.X t) _ (by decide) ?_
  rotate_left
  refine present (f.gamma) (f.U t) _ (by decide) ?_
  rotate_left
  refine absent (f.gamma) (f.Z t) _ (by decide) ?_
  rotate_left
  refine present (f.gamma) (f.V t) _ (by decide) ?_
  rotate_left
  refine absent (f.gamma) (f.Y t) _ (by decide) ?_
  rotate_left
  all_goals
    have h₁ := t.u.lo
    have h₂ := t.v.lo
    have h₃ := t.w.lo
    have h₄ := t.x.lo
    have h₅ := t.y.lo
    have h₆ := t.z.lo
    have k₁ := t.u.rest
    have k₂ := t.v.rest
    have k₃ := t.w.rest
    have k₄ := t.x.rest
    have k₅ := t.y.rest
    have k₆ := t.z.rest
    simp [X,Y,Z,U,V,W,mix_eval]
  all_goals positivity

private theorem sig2 (k : Knot) :
    Fits (f.wall t 2) (f.raw t k) (k ∈ seats 2) := by
  rcases knots k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  refine absent (f.alpha) (f.A) _ (by decide) ?_
  rotate_left
  refine present (f.alpha) (f.B) _ (by decide) ?_
  rotate_left
  refine present (f.alpha) (f.C) _ (by decide) ?_
  rotate_left
  refine absent (f.alpha) (f.X t) _ (by decide) ?_
  rotate_left
  refine absent (f.alpha) (f.U t) _ (by decide) ?_
  rotate_left
  refine present (f.alpha) (f.Z t) _ (by decide) ?_
  rotate_left
  refine present (f.alpha) (f.V t) _ (by decide) ?_
  rotate_left
  refine present (f.alpha) (f.Y t) _ (by decide) ?_
  rotate_left
  all_goals
    have h₁ := t.u.lo
    have h₂ := t.v.lo
    have h₃ := t.w.lo
    have h₄ := t.x.lo
    have h₅ := t.y.lo
    have h₆ := t.z.lo
    have k₁ := t.u.rest
    have k₂ := t.v.rest
    have k₃ := t.w.rest
    have k₄ := t.x.rest
    have k₅ := t.y.rest
    have k₆ := t.z.rest
    simp [X,Y,Z,U,V,W,mix_eval]
  all_goals positivity

private theorem sig3 (k : Knot) :
    Fits (f.wall t 3) (f.raw t k) (k ∈ seats 3) := by
  rcases knots k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absent (f.firstCut t) (f.A) _ (by decide) (by rw [firstA]; exact sub_pos.mpr t.u.inv)
  · exact absent (f.firstCut t) (f.B) _ (by decide) (by rw [firstB]; exact sub_pos.mpr t.v.inv)
  · exact absent (f.firstCut t) (f.C) _ (by decide) (by rw [firstC]; exact sub_pos.mpr t.w.inv)
  · exact present (f.firstCut t) (f.X t) _ (by decide) (by rw [X,mix_eval,firstW,firstU]; ring)
  · exact present (f.firstCut t) (f.U t) _ (by decide) (f.firstU t)
  · exact absent (f.firstCut t) (f.Z t) _ (by decide) (by rw [Z,mix_eval,firstW,mul_zero,zero_add,firstC]; exact mul_pos t.z.lo (sub_pos.mpr t.w.inv))
  · exact present (f.firstCut t) (f.V t) _ (by decide) (f.firstV t)
  · exact present (f.firstCut t) (f.Y t) _ (by decide) (by rw [Y,mix_eval,firstW,firstV]; ring)

private theorem sig4 (k : Knot) :
    Fits (f.wall t 4) (f.raw t k) (k ∈ seats 4) := by
  rcases knots k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact absent (f.lastCut t) (f.A) _ (by decide) (f.lastA t)
  · exact absent (f.lastCut t) (f.B) _ (by decide) (f.lastB t)
  · exact absent (f.lastCut t) (f.C) _ (by decide) (by rw [lastC]; exact sub_pos.mpr t.z.inv)
  · exact present (f.lastCut t) (f.X t) _ (by decide) (f.lastX t)
  · exact absent (f.lastCut t) (f.U t) _ (by decide) (by rw [lastU]; exact sub_pos.mpr t.x.inv)
  · exact present (f.lastCut t) (f.Z t) _ (by decide) (f.lastZ t)
  · exact absent (f.lastCut t) (f.V t) _ (by decide) (by rw [lastV]; exact sub_pos.mpr t.y.inv)
  · exact present (f.lastCut t) (f.Y t) _ (by decide) (f.lastY t)

private theorem sig5 (k : Knot) :
    Fits (f.wall t 5) (f.raw t k) (k ∈ seats 5) := by
  rcases knots k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  refine present (f.delta) (f.A) _ (by decide) ?_
  rotate_left
  refine present (f.delta) (f.B) _ (by decide) ?_
  rotate_left
  refine present (f.delta) (f.C) _ (by decide) ?_
  rotate_left
  refine absent (f.delta) (f.X t) _ (by decide) ?_
  rotate_left
  refine absent (f.delta) (f.U t) _ (by decide) ?_
  rotate_left
  refine absent (f.delta) (f.Z t) _ (by decide) ?_
  rotate_left
  refine absent (f.delta) (f.V t) _ (by decide) ?_
  rotate_left
  refine absent (f.delta) (f.Y t) _ (by decide) ?_
  rotate_left
  all_goals
    have h₁ := t.u.lo
    have h₂ := t.v.lo
    have h₃ := t.w.lo
    have h₄ := t.x.lo
    have h₅ := t.y.lo
    have h₆ := t.z.lo
    have k₁ := t.u.rest
    have k₂ := t.v.rest
    have k₃ := t.w.rest
    have k₄ := t.x.rest
    have k₅ := t.y.rest
    have k₆ := t.z.rest
    simp [X,Y,Z,U,V,W,mix_eval]
  all_goals first | positivity | exact Depth.hi _

theorem signature (i : Fin 6) (k : Knot) :
    Fits (f.wall t i) (f.raw t k) (k ∈ seats i) := by
  have cuts : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  rcases cuts i with rfl|rfl|rfl|rfl|rfl|rfl
  · exact f.sig0 t k
  · exact f.sig1 t k
  · exact f.sig2 t k
  · exact f.sig3 t k
  · exact f.sig4 t k
  · exact f.sig5 t k

theorem equals (i : Fin 6) (k : Knot) (e : k ∈ seats i) :
    (f.wall t i).atPt (f.raw t k) = 0 := (f.signature t i k).1 e

theorem positive (i : Fin 6) (k : Knot) (e : k ∉ seats i) :
    0 < (f.wall t i).atPt (f.raw t k) := (f.signature t i k).2 e

theorem nn (i : Fin 6) (k : Knot) :
    0 ≤ (f.wall t i).atPt (f.raw t k) := by
  by_cases e : k ∈ seats i
  · exact (f.equals t i k e).ge
  · exact (f.positive t i k e).le

end Frame
end VertexDecision.Cap.Patch
