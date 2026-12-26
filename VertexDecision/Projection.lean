import VertexDecision.Edges

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

def coord (swap : Bool) (x : V2) := if swap then x.2 else x.1

def Projected (swap : Bool) (x y : V2) :=
  ∀ v : V2, sq2 v = 1 → |coord (!swap) v| ≤ 1/10000 → |dot2 v (y-x)| < 3

def Room (swap : Bool) (n : ℝ) (x y : V2) :=
  |(y-x).1| ≤ 20 ∧ |(y-x).2| ≤ 20 ∧ |coord swap (y-x)| ≤ 11*n/4

variable {s n t u : ℝ} {x y v : V2} {swap : Bool} {xs : List V2}

theorem Short.projected (h : Short 3 x y) (swap : Bool) : Projected swap x y := by
  intro v unit _
  have e : (dot2 v (y-x))^2 + (det v (y-x))^2 = sq2 v * sq2 (y-x) := by
    unfold sq2 dot2 det
    ring
  rw [unit,one_mul] at e
  apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)).mp
  rw [sq_abs]
  unfold Short at h
  linarith [sq_nonneg (det v (y-x))]

theorem Trail.weaken {R T : V2 → V2 → Prop} (h : Trail R xs x)
    (p : ∀ a b, R a b → T a b) : Trail T xs x := by
  simpa using Trail.map id p h

private theorem abs_projection {x v : V2} (unit : sq2 v = 1) (tiny : |coord (!swap) v| ≤ 1/10000)
    (a : |x.1| ≤ 20) (b : |x.2| ≤ 20) :
    |dot2 v x| ≤ |coord swap x|+1/500 ∧ |dot2 v (perp x)| ≤ 40 := by
  have vu : |v.1| ≤ 1 ∧ |v.2| ≤ 1 := by
    unfold sq2 dot2 at unit
    rw [abs_le,abs_le]
    constructor <;> constructor <;> nlinarith [sq_nonneg v.1,sq_nonneg v.2]
  have aux (z w r k : ℝ) (l : |z| ≤ r) (e : |w| ≤ k) :
      |z*w| ≤ r*k := by
    rw [abs_mul]
    exact mul_le_mul l e (abs_nonneg _) ((abs_nonneg _).trans l)
  constructor
  · apply (abs_add_le (v.1*x.1) (v.2*x.2)).trans
    cases swap <;> simp only [coord,Bool.not_true,Bool.not_false,ite_true,
      Bool.false_eq_true,ite_false] at tiny ⊢
    · linarith [aux _ _ _ _ vu.1 (le_refl |x.1|),aux _ _ _ _ tiny b]
    · linarith [aux _ _ _ _ vu.2 (le_refl |x.2|),aux _ _ _ _ tiny a]
  · apply (abs_add_le (v.1*(-x.2)) (v.2*x.1)).trans
    linarith [aux _ _ _ _ vu.1 (by rwa [abs_neg] : |-x.2| ≤ 20),aux _ _ _ _ vu.2 a]

theorem Room.segments (h : Room swap n x y)
    (pos : 0 < s) (sm : s ≤ 1/10000) (lo : t ∈ Set.Icc (0:ℝ) 1)
    (hi : u ∈ Set.Icc (0:ℝ) 1) (step : |u-t| * n ≤ 1) :
    Projected swap (bend s x y t) (bend s x y u) := by
  intro v unit tiny
  obtain ⟨a,b⟩ := abs_projection unit tiny h.1 h.2.1
  have k := secant_bound pos sm lo hi
  have p := mul_le_mul k b (abs_nonneg _) (by norm_num)
  let g := delta s ^ 2 * (1-u-t)
  have eq : dot2 v (bend s x y u-bend s x y t) =
      (u-t)*(dot2 v (y-x) - g*dot2 v (perp (y-x))) := by
    rw [secant]
    simp [g,dot2]
    ring
  have lim : |dot2 v (y-x) - g*dot2 v (perp (y-x))| ≤ 11*n/4+1/100 := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    unfold g
    linarith [h.2.2]
  have delta' : |u-t| ≤ 1 := abs_le.mpr
    ⟨by linarith [lo.2,hi.1],by linarith [lo.1,hi.2]⟩
  rw [eq,abs_mul]
  linarith [mul_le_mul_of_nonneg_left lim (abs_nonneg (u-t))]

theorem Room.walk (h : Room swap 1 x y) (pos : 0 < s) (sm : s ≤ 1/10000)
    (first last : Bool) : Trail (Projected swap) (x :: (after s x y first ++ before s x y last)) y := by
  apply along_of_all (onArc s x y) ⟨0,⟨le_rfl,zero_le_one⟩,(bend_start _ _ _).symm⟩
  · intro z hz
    simp only [List.mem_append,List.mem_singleton] at hz
    rcases hz with a|rfl
    · obtain ⟨t,l,r,k⟩ := caps pos sm _ _ _ a
      exact ⟨t,⟨l,r⟩,k⟩
    exact ⟨1,⟨zero_le_one,le_rfl⟩,(bend_end _ _ _).symm⟩
  · rintro _ _ ⟨t,lo,rfl⟩ ⟨u,hi,rfl⟩
    apply h.segments pos sm lo hi
    rw [mul_one]
    exact abs_le.mpr ⟨by linarith [lo.2,hi.1],by linarith [lo.1,hi.2]⟩

theorem Room.middle (two : Bool) (h : Room swap (if two then 2 else 3) x y)
    (pos : 0 < s) (sm : s ≤ 1/10000) : Trail (Projected swap) (x :: Plate.middle s x y two) y := by
  cases two <;> simp only [Trail,Plate.middle,Bool.false_eq_true,ite_false,
    ite_true,List.cons_append,List.nil_append,Along,and_true] at h ⊢
  · refine ⟨?_,?_,?_⟩
    · simpa only [bend_start] using h.segments (t := 0) (u := 1/3) pos sm
        (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) (by norm_num)
    · exact h.segments pos sm (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) (by norm_num)
    · simpa only [bend_end] using h.segments (t := 2/3) (u := 1) pos sm
        (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) (by norm_num)
  · refine ⟨?_,?_⟩
    · simpa only [bend_start] using h.segments (t := 0) (u := 1/2) pos sm
        (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) (by norm_num)
    · simpa only [bend_end] using h.segments (t := 1/2) (u := 1) pos sm
        (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) (by norm_num)

end VertexDecision.Lock.Plate
