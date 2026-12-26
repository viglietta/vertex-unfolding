import VertexDecision.TenEndStrict

noncomputable section
namespace VertexDecision.Ten.End
open Flare

variable {d δ y z : ℝ}

private theorem impossible (a : Range d δ) (high : 2874/1000 ≤ y)
    {u v : ℝ} (unit : u*u+v*v=1) (pos : 0 ≤ v)
    (left : 3/2*u-9/50*(d*v) ≤ 36/25)
    (right : -(3/2)*u+9/50*(d*v) ≤ 36/25)
    (small : 3/4*u + y*v-237/400*(d*v) ≤ 36/25)
    (large : -(3/4)*u + y*v-33/80*(d*v) ≤ 36/25) : False := by
  have t : v ≤ 1 := by nlinarith only [unit,sq_nonneg u,sq_nonneg (v-1)]
  have e : 0 ≤ d*v := mul_nonneg a.pos.le pos
  have b := (mul_le_of_le_one_right a.pos.le t).trans a.small
  have n := mul_le_mul_of_nonneg_right high pos
  have h : v ≤ 502/1000 := by linarith only [small,large,b,n]
  have c : u*u ≤ (9601/10000:ℝ)^2 := by
    have s : -(9601/10000) ≤ u := by linarith only [right,e]
    have m : u ≤ 9601/10000 := by linarith only [left,b]
    simpa only [sq] using sq_le_sq' s m
  have g : 279/1000 < v := by
    by_contra! bad
    nlinarith only [unit,c,mul_le_mul_of_nonneg_right bad pos,bad]
  have f : 86/100 < u ∨ u < -(86/100) := by
    by_contra! bad
    nlinarith only [unit,sq_le_sq' bad.2 bad.1,mul_le_mul_of_nonneg_right h pos,h]
  rcases f with z|z <;> linarith only [small,large,z,n,b,g]

theorem width {S : Set V2} (a : Range d δ) (high : 2874/1000 ≤ y)
    (l : (-3/4,237/400*d) ∈ S) (r : (3/4,33/80*d) ∈ S) (q : (0,y) ∈ S) :
    ExceedsWidth S (36/25) := by
  intro u unit
  by_contra! bad
  have z₁ := bad _ l _ r
  have z₂ := bad _ r _ l
  have z₃ := bad _ q _ l
  have z₄ := bad _ q _ r
  have z₅ := bad _ l _ q
  have z₆ := bad _ r _ q
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at unit z₁ z₂ z₃ z₄ z₅ z₆
  rcases le_total 0 u.2 with e|e
  · apply impossible a high unit e <;> linarith only [z₁,z₂,z₃,z₄]
  apply impossible a high (u := -u.1) (v := -u.2) (by simpa using unit) (neg_nonneg.mpr e)
  all_goals linarith only [z₁,z₂,z₅,z₆]

def body {n : ℕ} (f : Fin n → V2) := convexHull ℝ (Set.range f)

theorem inside {n : ℕ} (f : Fin n → V2) (i : Fin n) : f i ∈ body f :=
  subset_convexHull ℝ _ ⟨i,rfl⟩

theorem comparison_width (a : Range d δ) (hi : 2874/1000 ≤ (y+z)/2) :
    ExceedsWidth (body (shape d δ (flat d y z) comparison)) (36/25) := by
  let f := shape d δ (flat d y z) comparison
  apply width a hi
  · simpa only [f,shape,expand,comparison,flat,frac,at_zero] using inside f 0
  · simpa only [f,shape,expand,comparison,flat,frac,at_zero] using inside f 3
  have p := convex_convexHull ℝ (Set.range f) (inside f 6) (inside f 7)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have eq : (1/2:ℝ) • f 6 + (1/2:ℝ) • f 7 = (0,(y+z)/2) := by
    apply Prod.ext <;>
      norm_num [f,shape,expand,comparison,flat,frac,at_zero]
    ring
  rw [eq] at p
  exact p

private theorem front_width {m : ℕ} (a : Range d δ) (hi : 2874/1000 ≤ y)
    (u v : V2) (c : Fin m → Index 7) (i j k : Fin m)
    (l : c i = (0,0)) (r : c j = (3,0)) (p : c k = (5,0)) :
    ExceedsWidth (body (shape d δ (front d u (0,y) v) c)) (36/25) := by
  let f := shape d δ (front d u (0,y) v) c
  apply width a hi
  · simpa only [f,shape,expand,l,front,frac,at_zero] using inside f i
  · simpa only [f,shape,expand,r,front,frac,at_zero] using inside f j
  simpa only [f,shape,expand,p,front,frac,at_zero] using inside f k

theorem pointed_width (a : Range d δ) :
    ExceedsWidth (body (shape d δ (tether d δ) pointed)) (36/25) ∧
    ExceedsWidth (body (shape d δ (upperR d) pointed)) (36/25) ∧
    ExceedsWidth (body (shape d δ (upperL d) pointed)) (36/25) ∧
    ExceedsWidth (body (shape d δ (fixedR d) lowerR)) (36/25) ∧
    ExceedsWidth (body (shape d δ (fixedL d) lowerL)) (36/25) := by
  refine ⟨front_width a ?_ _ _ pointed 0 3 6 rfl rfl rfl,
    front_width a ?_ _ _ pointed 0 3 6 rfl rfl rfl,
    front_width a ?_ _ _ pointed 0 3 6 rfl rfl rfl,
    front_width a ?_ _ _ lowerR 0 3 7 rfl rfl rfl,
    front_width a ?_ _ _ lowerL 0 3 6 rfl rfl rfl⟩ <;> linarith only [a.top]

theorem pendant_width (d δ : ℝ) :
    ExceedsWidth (body (shape d δ triangle pendant)) (7/50) := by
  let f := shape d δ triangle pendant
  intro u unit
  by_contra! bad
  have x := bad _ (inside f 3) _ (inside f 0)
  have y := bad _ (inside f 0) _ (inside f 3)
  have z := bad _ (inside f 6) _ (inside f 0)
  have w := bad _ (inside f 0) _ (inside f 6)
  simp only [f,shape,expand,pendant,triangle,frac,at_zero,dot2,Prod.fst_sub,Prod.snd_sub]
    at x y z w
  have b : (4*u.1+3*u.2)^2 ≤ (7/2:ℝ)^2 :=
    sq_le_sq' (by linarith only [y]) (by linarith only [x])
  have c : (-3*u.1+4*u.2)^2 ≤ (7/2:ℝ)^2 :=
    sq_le_sq' (by linarith only [w]) (by linarith only [z])
  unfold sq2 dot2 at unit
  linarith only [unit,b,c]

end VertexDecision.Ten.End
