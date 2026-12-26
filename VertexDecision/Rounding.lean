import VertexDecision.Rise

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

def shiftDir (d : V2) (k : ℝ) := d - k • perp d
def Tol (k : ℝ) := |k| ≤ 1/10^12
def Up (n d : V2) := ∀ k, Tol k → 0 < dot2 n (shiftDir d k)
def Rises (n x y : V2) (xs : List V2) :=
  ∃ h k, Tol h ∧ Tol k ∧ Chain n (shiftDir (y-x) h) (shiftDir (y-x) k) x y xs

variable {s t u v h k : ℝ} {n x y d : V2}

def angle (s t u : ℝ) := delta s^2 * (1-u-t)

private theorem tol (pos : 0 < s) (sm : s ≤ 1/10000)
    (a : t ∈ Set.Icc (0:ℝ) 1) (b : u ∈ Set.Icc (0:ℝ) 1) :
    Tol (angle s t u) := by
  obtain ⟨l,r,_,_,_,_,_⟩ := grade_range pos sm
  unfold Tol angle
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  have lim : |1-u-t| ≤ 1 := abs_le.mpr ⟨by linarith [a.2,b.2],by linarith [a.1,b.1]⟩
  nlinarith [mul_le_mul_of_nonneg_left lim (sq_nonneg (delta s))]

private theorem sec_edge (pos : 0 < s) (sm : s ≤ 1/10000)
    (a : t ∈ Set.Icc (0:ℝ) 1) (b : u ∈ Set.Icc (0:ℝ) 1)
    (dir : Up n (y-x)) (lt : t < u) :
    Chain n (shiftDir (y-x) (angle s t u)) (shiftDir (y-x) (angle s t u))
      (bend s x y t) (bend s x y u) [] :=
  straight (dir _ (tol pos sm a b)) (sub_pos.mpr lt) (secant _ _ _ _ _)

private theorem increasing (pos : 0 < s) (dir : Up n d) (t u v : ℝ) (lt : t < v) :
    0 < det (shiftDir d (angle s t u)) (shiftDir d (angle s u v)) := by
  have w : 0 < sq2 d := by
    have e := dir 0 (by norm_num [Tol])
    simp [shiftDir,dot2] at e
    by_contra! bad
    unfold sq2 dot2 at bad
    have a : d.1 = 0 := by nlinarith [sq_nonneg d.2]
    have b : d.2 = 0 := by nlinarith [sq_nonneg d.1]
    simp [a,b] at e
  have eq : det (shiftDir d (angle s t u)) (shiftDir d (angle s u v)) =
      (v-t)*delta s^2*sq2 d := by simp [angle,shiftDir,perp,sq2,dot2,det]; ring
  rw [eq]
  have := sub_pos.mpr lt
  unfold delta
  positivity

theorem Up.straight (dir : Up n (y-x)) : Rises n x y [] := by
  have zero : Tol 0 := by norm_num [Tol]
  have p := dir 0 zero
  simp only [shiftDir,zero_smul,sub_zero] at p
  refine ⟨0,0,zero,zero,?_⟩
  simpa [shiftDir] using single p

theorem Up.one (dir : Up n (y-x)) (pos : 0 < s) (sm : s ≤ 1/10000)
    (a : 0 < t) (b : t < 1) : Rises n x y [bend s x y t] := by
  have z : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have p : t ∈ Set.Icc (0:ℝ) 1 := ⟨a.le,b.le⟩
  have q : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have l := sec_edge pos sm z p dir a
  have r := sec_edge pos sm p q dir b
  refine ⟨_,_,tol pos sm z p,tol pos sm p q,?_⟩
  simpa only [bend_start,bend_end,List.nil_append] using l.join r (increasing pos dir _ _ _ zero_lt_one)

theorem Up.two (dir : Up n (y-x)) (pos : 0 < s) (sm : s ≤ 1/10000)
    (a : 0 < t) (b : t < u) (c : u < 1) : Rises n x y [bend s x y t,bend s x y u] := by
  have z : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have p : t ∈ Set.Icc (0:ℝ) 1 := ⟨a.le,(b.trans c).le⟩
  have r : u ∈ Set.Icc (0:ℝ) 1 := ⟨(a.trans b).le,c.le⟩
  have q : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have l := sec_edge pos sm z p dir a
  have m := sec_edge pos sm p r dir b
  have h := sec_edge pos sm r q dir c
  refine ⟨_,_,tol pos sm z p,tol pos sm r q,?_⟩
  have t₁ := l.join m (increasing pos dir _ _ _ (a.trans b))
  simpa only [bend_start,bend_end,List.nil_append,List.cons_append] using
    t₁.join h (increasing pos dir _ _ _ (b.trans c))

theorem Up.arc (dir : Up n (y-x)) (pos : 0 < s) (sm : s ≤ 1/10000) (a b : Bool) :
    Rises n x y (after s x y a ++ before s x y b) := by
  obtain ⟨h,k,_,_,_,_,_⟩ := grade_range pos sm
  cases a <;> cases b
  · exact dir.straight
  · exact dir.one (t := 1-delta s) pos sm (by linarith) (by linarith)
  · exact dir.one (t := delta s) pos sm h (by linarith)
  · exact dir.two (t := delta s) (u := 1-delta s) pos sm h (by linarith) (by linarith)

theorem Up.divided (dir : Up n (y-x)) (pos : 0 < s) (sm : s ≤ 1/10000) (two : Bool) :
    Rises n x y (middle s x y two) := by
  cases two
  · exact dir.two (t := 1/3) (u := 2/3) pos sm (by norm_num) (by norm_num) (by norm_num)
  · exact dir.one (t := 1/2) pos sm (by norm_num) (by norm_num)

theorem Up.fine (dir : Up n (y-x)) (pos : 0 < s) (sm : s ≤ 1/10000)
    (a : 0 < t) (b : t < 1) :
    ∃ h k, Tol h ∧ Tol k ∧ |h| ≤ s/1000 ∧ |k| ≤ s/1000 ∧
      Chain n (shiftDir (y-x) h) (shiftDir (y-x) k) x y [bend s x y t] := by
  have z : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have p : t ∈ Set.Icc (0:ℝ) 1 := ⟨a.le,b.le⟩
  have q : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have l := sec_edge pos sm z p dir a
  have r := sec_edge pos sm p q dir b
  have small (w : ℝ) (hw : |w| ≤ 1) : |delta s^2 * w| ≤ s/1000 := by
    obtain ⟨i,j,_,_,_,_,_⟩ := grade_range pos sm
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg (delta s))]
  refine ⟨_,_,tol pos sm z p,tol pos sm p q,small _ ?_,small _ ?_,?_⟩
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  simpa only [bend_start,bend_end,List.nil_append] using l.join r (increasing pos dir _ _ _ zero_lt_one)

end VertexDecision.Lock.Plate
