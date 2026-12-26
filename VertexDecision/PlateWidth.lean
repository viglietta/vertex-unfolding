import VertexDecision.Bond
import VertexDecision.Width

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

variable {s w : ℝ} {A : Set V2} {u x y : V2} {a b c d : Label}
  {own : Bool} {f : Front}

theorem test_width
    (h : ∀ v : V2, sq2 v = 1 → (∀ x ∈ A, ∀ y ∈ A, |dot2 v (x-y)| ≤ w) → False) :
    ExceedsWidth A w := by
  intro v unit
  by_contra! bad
  apply h v unit
  intro x hx y hy
  have rev : dot2 v (y-x) = -dot2 v (x-y) := by simp [dot2]; ring
  exact abs_le.mpr ⟨by linarith [bad y hy x hx],bad _ hx _ hy⟩

theorem ordinary_width (sm : s ≤ 1/10000) (a b c d : Label) :
    ExceedsWidth (corners (ordinary s a b c d)) (7/2) := by
  apply test_width
  intro v unit bad
  let p := short s
  have point (e f : Label) : p ∈ piece s e f := by
    simp [piece,show p ∈ rear s e from finish s e]
  have x : p ∈ corners (ordinary s a b c d) := by simp [ordinary,corners,point]
  have y : turn p ∈ corners (ordinary s a b c d) := by
    simp only [ordinary,corners,Set.mem_ofPred_eq,List.mem_append]
    exact .inl (.inl (.inr (List.mem_map.mpr ⟨_,point b c,rfl⟩)))
  have z : turn (turn p) ∈ corners (ordinary s a b c d) := by
    simp only [ordinary,corners,Set.mem_ofPred_eq,List.mem_append]
    exact .inl (.inr (List.mem_map.mpr ⟨_,point c d,rfl⟩))
  have r : turn (turn (turn p)) ∈ corners (ordinary s a b c d) := by
    simp only [ordinary,corners,Set.mem_ofPred_eq,List.mem_append]
    exact .inr (List.mem_map.mpr ⟨_,point d a,rfl⟩)
  have m := sq_le_sq' (abs_le.mp (bad _ x _ z)).1 (abs_le.mp (bad _ x _ z)).2
  have n := sq_le_sq' (abs_le.mp (bad _ y _ r)).1 (abs_le.mp (bad _ y _ r)).2
  have eq : dot2 v (p-turn (turn p))^2 +
      dot2 v (turn p-turn (turn (turn p)))^2 = ((5-2*s)^2+4)*sq2 v := by
    simp [p,short,turn,dot2,sq2]
    ring
  rw [unit] at eq
  linarith [sq_nonneg s]

private theorem apex (pos : 0 < s) (sm : s ≤ 1/10000) (ok : f.admissible) :
    ∃ z ∈ front s f, |z.1| ≤ 1/4 ∧ 7 ≤ z.2 := by
  cases f with
  | test h m =>
    have ranges : |h| ≤ 1/10 ∧ |m| ≤ 1 := ok
    refine ⟨(1/4,5/2*(3+h+m/10)),by simp [front],by norm_num,?_⟩
    simp only
    linarith [(abs_le.mp ranges.1).1,(abs_le.mp ranges.2).1]
  | tether =>
    refine ⟨(0,5/2*(3-s^2)),by simp [front,tip],by norm_num,?_⟩
    simp only
    nlinarith
  | jaw up forward =>
    exact ⟨(0,15/2),by simp [front,tip],by norm_num,by norm_num⟩

private theorem triangle_width (hx : x ∈ A) (hy : y ∈ A)
    (lx : x.1 = -7/4) (ry : y.1 = 7/4)
    (left : 10/100 ≤ x.2 ∧ x.2 ≤ 11/100)
    (right : 15/100 ≤ y.2 ∧ y.2 ≤ 16/100)
    (ap : ∃ z ∈ A, |z.1| ≤ 1/4 ∧ 7 ≤ z.2) :
    ExceedsWidth A 3 := by
  obtain ⟨z,hz,small,high⟩ := ap
  apply test_width
  intro v unit bad
  have box : |v.2| ≤ 1 := by
    unfold sq2 dot2 at unit
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg v.1]
  have e : |v.2*(y.2-x.2)| ≤ 6/100 := by
    rw [abs_mul]
    have lim : |y.2-x.2| ≤ 6/100 := abs_le.mpr ⟨by linarith,by linarith⟩
    exact (mul_le_mul box lim (abs_nonneg _) zero_le_one).trans (by norm_num)
  have vx : |v.1| ≤ 7/8 := by
    obtain ⟨l,r⟩ := abs_le.mp (bad _ hy _ hx)
    simp only [dot2,Prod.fst_sub,Prod.snd_sub,lx,ry] at l r
    obtain ⟨a,b⟩ := abs_le.mp e
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have w : |v.1*z.1| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_mul vx small (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have vy : |v.2| ≤ 12/25 := by
    obtain ⟨l,r⟩ := abs_le.mp (bad _ hz _ hx)
    obtain ⟨a,b⟩ := abs_le.mp (bad _ hz _ hy)
    obtain ⟨q,k⟩ := abs_le.mp w
    simp only [dot2,Prod.fst_sub,Prod.snd_sub,lx,ry] at l r a b
    have den : 68/5 ≤ 2*z.2-x.2-y.2 := by linarith
    apply abs_le.mpr
    constructor
    · by_contra! neg
      linarith [mul_le_mul_of_nonpos_left den (by linarith : v.2 ≤ 0)]
    · by_contra! plus
      linarith [mul_le_mul_of_nonneg_left den (by linarith : 0 ≤ v.2)]
  have X := sq_le_sq' (abs_le.mp vx).1 (abs_le.mp vx).2
  have Y := sq_le_sq' (abs_le.mp vy).1 (abs_le.mp vy).2
  unfold sq2 dot2 at unit
  linarith

theorem station_width (pos : 0 < s) (sm : s ≤ 1/10000) (own : Bool) (ok : f.admissible) :
    ExceedsWidth (corners (station s own f)) 3 := by
  have den : 0 < 157601-31920*s := by linarith
  have lo : 1/5 < slope s := (lt_div_iff₀ den).mpr (by linarith)
  have hi : slope s < 21/100 := (div_lt_iff₀ den).mpr (by linarith)
  refine triangle_width (x := leftEnd s .station) (y := rightEnd s .station)
    (by simp [corners,station]) (by simp [corners,station]) rfl rfl ?_ ?_ ?_
  · simp only [leftEnd]; constructor <;> linarith
  · simp only [rightEnd]; constructor <;> linarith
  · obtain ⟨z,hz,p,q⟩ := apex pos sm ok
    exact ⟨z,by simp [corners,station,hz],p,q⟩

theorem width {a : Pattern own} (pos : 0 < s) (sm : s ≤ 1/10000) (ok : a.admissible) :
    ExceedsWidth (face s a) 3 := by
  cases a with
  | tile b c d valid =>
    intro v unit
    obtain ⟨x,hx,y,hy,w⟩ := ordinary_width sm (attached own) b c d v unit
    exact ⟨x,hx,y,hy,by linarith⟩
  | special k => exact station_width (f := k) pos sm own ok

end VertexDecision.Lock.Plate
