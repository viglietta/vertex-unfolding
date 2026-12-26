import VertexDecision.UniversalWriteSocket

noncomputable section
namespace VertexDecision.UniversalWrite
open Flare Lock Lock.Plate

variable {s h t : ℝ} {d z : V2} {A : Set V2}

theorem hull_bound {n : V2} {r : ℝ}
    (h : ∀ x ∈ A, dot2 n x ≤ r) (hz : z ∈ convexHull ℝ A) : dot2 n z ≤ r := by
  have lin : IsLinearMap ℝ (dot2 n) := by
    constructor
    · intro a b
      simp [dot2]
      ring
    intro a b
    simp [dot2]
    ring
  exact convexHull_min (t:={x | dot2 n x ≤ r}) (fun x m => h x m)
    (convex_halfSpace_le lin r) hz

theorem hull_heights {r : ℝ} (h : ∀ x ∈ A, x.2 ≤ r) (hz : z ∈ convexHull ℝ A) :
    z.2 ≤ r := by
  simpa [dot2] using hull_bound (n:=(0,1)) (r:=r)
    (fun x hx => by simpa [dot2] using h x hx) hz

theorem hull_depth {r : ℝ} (h : ∀ x ∈ A, r ≤ x.2) (hz : z ∈ convexHull ℝ A) :
    r ≤ z.2 := by
  simpa [dot2] using hull_bound (n:=(0,-1)) (r:= -r)
    (fun x hx => by simpa [dot2] using h x hx) hz

theorem hull_cone {p : V2} {k : ℝ} (h : ∀ x ∈ A, |x.1-p.1| ≤ k*(x.2-p.2))
    (hz : z ∈ convexHull ℝ A) : |z.1-p.1| ≤ k*(z.2-p.2) := by
  have l : ∀ x ∈ A, dot2 (-1,-k) x ≤ dot2 (-1,-k) p := by
    intro x hx
    simp only [dot2]
    linarith only [(abs_le.mp (h x hx)).1]
  have r : ∀ x ∈ A, dot2 (1,-k) x ≤ dot2 (1,-k) p := by
    intro x hx
    simp only [dot2]
    linarith only [(abs_le.mp (h x hx)).2]
  have a := hull_bound l hz
  have b := hull_bound r hz
  simp only [dot2] at a b
  exact abs_le.mpr ⟨by linarith only [a],by linarith only [b]⟩

theorem lower_narrow (pos : 0 < h) (sm : h ≤ 1/10^16)
    (small : |d.1| ≤ 1/10000000) (tall : 99 ≤ d.2) (short : d.2 ≤ 101)
    (pt : z ∈ rectangle h d) : |z.1| ≤ (1/200000000)*z.2 := by
  obtain ⟨a,ha,rfl⟩ := pt
  obtain ⟨dl,dr⟩ := abs_le.mp small
  rcases bar_points pos sm ha with rfl|rfl|⟨l,r,m⟩
  · simp [footpath,place]
  · simp [footpath,E,place]
    linarith
  have ax : |a.1*d.1| ≤ 4/5*(1/10000000) := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ a.1)]
    exact mul_le_mul r small (abs_nonneg _) (by norm_num)
  have bx : |a.2*d.2| ≤ (2*thin)*101 := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ d.2)]
    exact mul_le_mul m short (by linarith) (by unfold thin; norm_num)
  have by' : |a.2*d.1| ≤ (2*thin)*(1/10000000) := by
    rw [abs_mul]; exact mul_le_mul m small (abs_nonneg _) (by unfold thin; norm_num)
  have left := mul_le_mul_of_nonneg_right l (by linarith : 0 ≤ d.2)
  simp only [footpath,place,perp,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_le,thin] at ax bx by' ⊢
  constructor <;> linarith

theorem lower_contact (pos : 0 < s) (sm : s ≤ 1/10000)
    (hp : 0 < h) (hs : h ≤ 1/10^16) (dx : |d.1| ≤ 1/10000000)
    (lo : 99 ≤ d.2) (hi : d.2 ≤ 101) :
    convexHull ℝ (rectangle h d) ∩ convexHull ℝ (jaw s 0 false true) = {0} := by
  have b : (0 : V2) ∈ rectangle h d :=
    ⟨0,by simp [outline,Lock.Plate.corners],by simp [footpath,place]⟩
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨subset_convexHull ℝ _ b,subset_convexHull ℝ _ (jaw_tips s 0 false true).1⟩)
  rintro z ⟨j,k⟩
  have base (x) (a : x ∈ rectangle h d) :
      |x.1-(0:V2).1| ≤ (1/200000000)*(x.2-(0:V2).2) := by
    simpa using lower_narrow hp hs dx lo hi a
  have bound (x) (a : x ∈ jaw s 0 false true) :
      dot2 (1,1/100000000) x ≤ 0 := by
    have f := (jaw_limits pos sm a).1.2.1
    simp [hand,ratio] at f
    simp [dot2]
    linarith only [f]
  have a := hull_cone base j
  have e := hull_bound bound k
  simp [abs_le,dot2] at a e
  apply Set.mem_singleton_iff.mpr
  apply Prod.ext <;> simp <;> linarith

theorem tip_contact (hp : 0 < h) (hs : h ≤ 1/10^16) (tp : 0 < t) (ts : t ≤ 1/100)
    (dx : |d.1| ≤ 1/10000000) (lo : 99 ≤ d.2) (hi : d.2 ≤ 101) :
    convexHull ℝ (rectangle h d) ∩ convexHull ℝ (triangleEnd t d) = {d} := by
  have a : d ∈ rectangle h d :=
    ⟨E,by simp [outline,Lock.Plate.corners,bar],by simp [footpath,place,E]⟩
  have b : d ∈ triangleEnd t d :=
    ⟨0,by simp [outline,Lock.Plate.corners],by simp [hat,world,place]⟩
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨subset_convexHull ℝ _ a,subset_convexHull ℝ _ b⟩)
  rintro z ⟨j,k⟩
  have e := hull_cone (fun _ q => (plank_limits hp hs dx lo hi q).2) j
  have f := hull_depth (fun _ q => sub_nonneg.mp (hat_limits tp ts q).2.1) k
  rw [abs_le] at e
  apply Set.mem_singleton_iff.mpr
  apply Prod.ext <;> linarith

structure SocketClear (s h t : ℝ) (d : V2) : Prop extends SocketMotion s h t d where
  footPin : convexHull ℝ (rectangle h d) ∩ convexHull ℝ (jaw s 0 false true) = {0}
  tipPin : convexHull ℝ (rectangle h d) ∩ convexHull ℝ (triangleEnd t d) = {d}
  cross : ∀ i j, Disjoint (convexHull ℝ (jaw s 0 false i)) (convexHull ℝ (jaw s d true j))
  distant : ∀ i, Disjoint (convexHull ℝ (jaw s 0 false i)) (convexHull ℝ (triangleEnd t d))

theorem all_clear (pos : 0 < s) (sm : s ≤ 1/10000)
    (hp : 0 < h) (hs : h ≤ 1/10^16) (tp : 0 < t) (ts : t ≤ 1/100)
    (dx : |d.1| ≤ 1/10000000) (lo : 99 ≤ d.2) (hi : d.2 ≤ 101) :
    SocketClear s h t d := by
  refine ⟨retract_socket pos sm hp hs tp ts dx lo hi,
    lower_contact pos sm hp hs dx lo hi,tip_contact hp hs tp ts dx lo hi,?_,?_⟩
  · intro i j
    refine Set.disjoint_left.mpr ?_
    intro x a b
    have l := hull_heights (jaw_height pos sm 0 false i).1 a
    have r := hull_depth (jaw_height pos sm d true j).2 b
    simp only [Prod.snd_zero] at l
    linarith
  intro i
  refine Set.disjoint_left.mpr ?_
  intro x a b
  have l := hull_heights (jaw_height pos sm 0 false i).1 a
  have r := hull_depth (fun _ q => sub_nonneg.mp (hat_limits tp ts q).2.1) b
  simp only [Prod.snd_zero] at l
  linarith

theorem strict_socket {x y k : ℝ} (pos : 0 < s) (sm : s ≤ 1/10000)
    (hx : |x| ≤ 1/10000000) (hy : |y| ≤ 1/10000) (hk : |k| ≤ 1/1000)
    (test : Socket.Test x y k) :
    let d := hub x y
    Probe s ((delta s)^2) (delta s) k x y (footpath d) (hat d) ∧
    SocketClear s ((delta s)^2) (delta s) d := by
  intro d
  obtain ⟨hp,hs,tp,ts⟩ := rounding pos sm
  refine ⟨(socket_of_test pos sm hx hy hk test).1,all_clear pos sm hp hs tp ts hx ?_ ?_⟩
  · unfold d hub; linarith [(abs_le.mp hy).1]
  unfold d hub; linarith [(abs_le.mp hy).2]

end VertexDecision.UniversalWrite
