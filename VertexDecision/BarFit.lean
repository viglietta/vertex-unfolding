import VertexDecision.JawCone

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

variable {s h t k x y : ℝ} {z d a : V2} {A : Set V2} {w : Bool}

def rectangle (h : ℝ) (d : V2) := plank h (footpath d)
def hat (d : V2) := world d (4/25,3/25) (-3/25,4/25)
def triangleEnd (t : ℝ) (d : V2) := endCap t (hat d)

theorem place_plank (h : ℝ) (len : sq2 d = 10000+k^2) : Plank h k (footpath d) := by
  refine ⟨by simp [footpath,place],?_⟩
  intro a _ b _
  rw [←len]
  simp [footpath,place,sq2,dot2,perp]
  ring

theorem place_hat (t : ℝ) (d : V2) : EndCap t (footpath d E) (hat d) := by
  refine ⟨by simp [hat,world,footpath,place,E],?_⟩
  intro a _ b _
  simp [hat,world,place,sq2,dot2]
  ring

theorem bar_points (pos : 0 < h) (sm : h ≤ 1/10^16) (pt : z ∈ outline (bar h)) :
    z = 0 ∨ z = E ∨ (1/5 ≤ z.1 ∧ z.1 ≤ 4/5 ∧ |z.2| ≤ 2*thin) := by
  simp only [outline,corners,Set.mem_ofPred_eq,bar,List.mem_cons,List.not_mem_nil,or_false] at pt
  rcases pt with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl rfl
  all_goals first | exact .inr (.inl rfl) | apply Or.inr; apply Or.inr
  all_goals
    simp only [thin,next,E,lower,upper,perp,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,
      Prod.snd_zero,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_le]
    repeat' apply And.intro
    all_goals linarith

def Stays (d z : V2) :=
  |z.1| ≤ ratio false*z.2 ∧ |z.1-d.1| ≤ -(2/5)*(z.2-d.2)

theorem Stays.height (h : Stays d z) : 0 ≤ z.2 ∧ z.2 ≤ d.2 := by
  obtain ⟨l,r⟩ := h
  simp only [ratio,Bool.false_eq_true,ite_false] at l
  constructor <;> linarith [abs_nonneg z.1,abs_nonneg (z.1-d.1)]

theorem Stays.width (h : Stays d z) (tall : d.2 ≤ 101) : |z.1| ≤ 1/100 := by
  have q := h.1
  simp only [ratio,Bool.false_eq_true,ite_false] at q
  linarith [h.height.2]

theorem plank_limits (pos : 0 < h) (sm : h ≤ 1/10^16)
    (small : |d.1| ≤ 1/10000000) (tall : 99 ≤ d.2) (short : d.2 ≤ 101)
    (pt : z ∈ rectangle h d) : Stays d z := by
  obtain ⟨a,ha,rfl⟩ := pt
  obtain ⟨dl,dr⟩ := abs_le.mp small
  rcases bar_points pos sm ha with rfl|rfl|⟨l,r,m⟩
  · simp [Stays,footpath,place,abs_le]; constructor <;> linarith
  · simp [Stays,footpath,E,place,ratio]; linarith
  have ax : |a.1*d.1| ≤ 4/5*(1/10000000) := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ a.1)]
    exact mul_le_mul r small (abs_nonneg _) (by norm_num)
  have bx : |a.2*d.2| ≤ (2*thin)*101 := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ d.2)]
    exact mul_le_mul m short (by linarith) (by unfold thin; norm_num)
  have by' : |a.2*d.1| ≤ (2*thin)*(1/10000000) := by
    rw [abs_mul]; exact mul_le_mul m small (abs_nonneg _) (by unfold thin; norm_num)
  have left := mul_le_mul_of_nonneg_right l (by linarith : 0 ≤ d.2)
  have right := mul_le_mul_of_nonneg_right r (by linarith : 0 ≤ d.2)
  simp only [Stays,ratio,footpath,place,perp,Bool.false_eq_true,ite_false,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_le,thin] at ax bx by' ⊢
  repeat' apply And.intro
  all_goals linarith

theorem hat_limits (pos : 0 < t) (sm : t ≤ 1/100) (pt : z ∈ triangleEnd t d) :
    |z.1-d.1| ≤ ratio true*(z.2-d.2) ∧ 0 ≤ z.2-d.2 ∧ z.2-d.2 ≤ 1/2 := by
  obtain ⟨q,hq,rfl⟩ := pt
  have short : t^2 ≤ t/100 := by nlinarith
  have small : 0 < trim t := mul_pos (by positivity) (by linarith)
  have thin : trim t ≤ t/100 := by
    calc
      _ ≤ t^3 := mul_le_of_le_one_right (by positivity) (by linarith)
      _ ≤ t/100 := by nlinarith [mul_le_mul_of_nonneg_left short pos.le]
  simp only [outline,corners,Set.mem_ofPred_eq,pendant,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [hat,world,place,E,N,ratio,ite_true,Prod.fst_add,Prod.snd_add,
      Prod.fst_zero,Prod.snd_zero,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_le] <;>
    repeat' apply And.intro
  all_goals linarith [sq_nonneg t]

theorem cone_apart {p : V2} {u : Bool} {c : ℝ}
    (pos : 0 < s) (sm : s ≤ 1/10000) (w : Bool) (test : c = ratio u ∨ c = -(2/5))
    (safe : ∀ z ∈ A, |z.1-p.1| ≤ c*(z.2-p.2)) : Apart A (jaw s p u w) := by
  refine .inr (.inr ⟨(hand w,-c),dot2 (hand w,-c) p,?_,?_,?_⟩)
  · cases w <;> norm_num [hand]
  · intro z hz
    obtain ⟨l,r⟩ := abs_le.mp (safe z hz)
    cases w <;> simp [hand,dot2] <;> linarith
  · intro z hz
    have H := (jaw_limits pos sm hz).1
    simp only [dot2]
    rcases test with rfl|rfl
    · linarith [H.2.1]
    · linarith [H.2.2]

theorem jaws_apart (pos : 0 < s) (sm : s ≤ 1/10000) (d : V2) (u : Bool) :
    Apart (jaw s d u true) (jaw s d u false) := by
  apply WestOf.side (h := d.1)
  · intro z hz
    have k := (jaw_limits pos sm hz).1.1
    simp only [hand,ite_true] at k; linarith
  · intro z hz
    have k := (jaw_limits pos sm hz).1.1
    simp only [hand,Bool.false_eq_true,ite_false] at k; linarith

theorem jaw_height (pos : 0 < s) (sm : s ≤ 1/10000) (d : V2) (u f : Bool) :
    low (jaw s d u f) (d.2+21/10) ∧ high (jaw s d u f) (d.2-21/10) := by
  constructor <;> intro z hz <;>
    linarith [(abs_le.mp (jaw_limits pos sm hz).2.2).1,(abs_le.mp (jaw_limits pos sm hz).2.2).2]

theorem rail_below (pos : 0 < s) (sm : s ≤ 1/10000) (i : Fin 5) : low (rail s i) (-7) := by
  intro z hz
  have h := (abs_le.mp (tile_square pos sm hz).near.2).2
  simp only [beamCenter,Prod.snd_sub] at h; linarith

end VertexDecision.Lock.Plate
