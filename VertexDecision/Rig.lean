import VertexDecision.Arm

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare
open VertexDecision.Slide (Near Tether Axes)

variable {s h : ℝ} {p q u v b : V2} {A B : Set V2} {f g : V2 → V2}

def central (s : ℝ) (p : V2) (A : Set V2) :=
  belt A (9/10) ∧ high A (p.2-(3-s^2)) ∧ low A (3-s^2)

theorem central.off_top (c : central s p A) (pos : 0 < s) (sm : s ≤ 1/10000) (i : Arm) :
    Apart A (topArm s i) := by
  by_cases r : xArm i = 0
  · have y : (yArm i : ℝ) = 2 := (arm_side i).resolve_left (by norm_num [r])
    apply c.2.2.over
    intro z hz
    have l := (abs_le.mp (top_box pos sm i z hz).2).1
    simp only [Prod.snd_sub,y] at l
    linarith
  · have x : 1 ≤ (xArm i : ℝ) := by exact_mod_cast (show 1 ≤ xArm i by omega)
    apply WestOf.side (h := 9/10) (fun z hz => (abs_le.mp (c.1 _ hz)).2)
    intro z hz
    have l := (abs_le.mp (top_box pos sm i z hz).1).1
    simp only [Prod.fst_sub] at l
    linarith

theorem central.off_bot (c : central s p A) (pos : 0 < s) (sm : s ≤ 1/10000)
    (x : |p.1| ≤ 1/10) (i : Arm) : Apart (botArm s p i) A := by
  by_cases r : xArm i = 0
  · have y : (yArm i : ℝ) = 2 := (arm_side i).resolve_left (by norm_num [r])
    apply low.over _ c.2.1
    intro z hz
    have l := (abs_le.mp (bot_box pos sm p i z hz).2).2
    simp only [Prod.snd_sub,y] at l
    linarith
  · have a : 1 ≤ (xArm i : ℝ) := by exact_mod_cast (show 1 ≤ xArm i by omega)
    apply WestOf.side (h := -(9/10)) _ (fun z hz => (abs_le.mp (c.1 _ hz)).1)
    intro z hz
    have l := (abs_le.mp (bot_box pos sm p i z hz).1).2
    simp only [Prod.fst_sub] at l
    linarith [(abs_le.mp x).2]

theorem tether_zone (pos : 0 < s) (sm : s ≤ 1/10000) (p : V2) :
    high (tetherFace s p E N) (p.2-(3-s^2)) ∧ low (tetherFace s p E N) p.2 ∧
    (∀ z ∈ tetherFace s p E N, |z.1-p.1| ≤ 4/5) := by
  have bound (z : V2) (pt : z ∈ tetherFace s p E N) :
      p.2-(3-s^2) ≤ z.2 ∧ z.2 ≤ p.2 ∧ |z.1-p.1| ≤ 4/5 := by
    obtain ⟨q,hq,rfl⟩ := pt
    have ht := tether_ceiling pos sm hq
    simp [stand,world,place,E,N,abs_le]
    rcases station_zone (f := .tether) pos sm trivial hq with rfl|⟨i,j,k⟩
    · norm_num
      constructor <;> nlinarith
    · simp only [Front.radius,abs_le] at i
      repeat' apply And.intro
      all_goals linarith
  exact ⟨fun _ hz => (bound _ hz).1,fun _ hz => (bound _ hz).2.1,fun _ hz => (bound _ hz).2.2⟩

theorem fixed_zone (pos : 0 < s) (sm : s ≤ 1/10000) :
    high (upperTip s) 0 ∧ low (upperTip s) (3-s^2) ∧ belt (upperTip s) (4/5) := by
  have bound (z : V2) (pt : z ∈ upperTip s) :
      0 ≤ z.2 ∧ z.2 ≤ 3-s^2 ∧ |z.1| ≤ 4/5 := by
    obtain ⟨q,hq,rfl⟩ := pt
    have ht := tether_ceiling pos sm hq
    simp [stand,world,place,E,N,abs_le]
    rcases station_zone (f := .tether) pos sm trivial hq with rfl|⟨i,j,k⟩
    · norm_num
      left
      nlinarith
    · simp only [Front.radius,abs_le] at i
      repeat' apply And.intro
      all_goals linarith
  exact ⟨fun _ hz => (bound _ hz).1,fun _ hz => (bound _ hz).2.1,fun _ hz => (bound _ hz).2.2⟩

structure Core (s h : ℝ) (p u v b : V2) (f g : V2 → V2) : Prop where
  axis : Axes u v
  upper : marked s h 0 b f
  lower : marked s h p b g
  one : Apart (tetherFace s p u v) (upperTip s)
  two : Apart (tetherFace s p u v) (f '' outline (link h))
  three : Apart (tetherFace s p u v) (g '' outline (link h))
  four : Apart (g '' outline (link h)) (f '' outline (link h))
  five : Apart (f '' outline (link h)) (upperTip s)
  six : Apart (g '' outline (link h)) (upperTip s)

def centralFaces (s h : ℝ) (p u v : V2) (f g : V2 → V2) : Set (Set V2) :=
  {tetherFace s p u v,upperTip s,f '' outline (link h),g '' outline (link h)}

structure Rig (s h : ℝ) (p u v b : V2) (f g : V2 → V2) : Prop extends Core s h p u v b f g where
  up : Pairwise (fun i j => Apart (topArm s i) (topArm s j))
  down : Pairwise (fun i j => Apart (arm s p u v i) (arm s p u v j))
  cross : ∀ i j, Apart (arm s p u v i) (topArm s j)
  clear : ∀ A ∈ centralFaces s h p u v f g, ∀ i, Apart A (topArm s i) ∧ Apart (arm s p u v i) A

theorem Rig.read (r : Rig s h p u v b f g) (pos : 0 < s) (sm : s ≤ 1/10000) :
    Tether s p u v := by
  have e := r.cross 6 6
  rw [top_end,bot_end] at e
  exact ⟨pos,sm,r.axis,tips pos r.axis r.one,keys pos sm r.axis (backward e),
    b,by simpa [sq2,dot2] using r.upper.length,r.lower.length⟩

theorem create_rig (pos : 0 < s) (sm : s ≤ 1/10000) (thin : |h| ≤ 1/10)
    (x : |p.1| ≤ s^2/100) (y : |p.2+2*s^2| ≤ s^2/100) :
    ∃ b : V2, Rig s h p E N b (path 0 b) (path p b) ∧
      (∀ A ∈ centralFaces s h p E N (path 0 b) (path p b), central s p A) := by
  obtain ⟨b,l,r,i,j⟩ := Slide.bend_exists (by positivity : 0 < s^2) x y
  obtain ⟨pb,neg,k1,k2,low1,high1,low2,high2⟩ :=
    link_layout (by positivity : 0 < s^2) thin x y i j
  obtain ⟨lo,hi,belt'⟩ := tether_zone pos sm p
  obtain ⟨left,right,top⟩ := fixed_zone pos sm
  have xr : |p.1| ≤ 1/10 := by nlinarith
  have px : p.2 < 0 := pb.trans neg
  have gap : 0 ≤ 3-s^2 := by nlinarith
  have fine : 3*s^2 ≤ 9/10 := by nlinarith
  have all (A : Set V2) (pt : A ∈ centralFaces s h p E N (path 0 b) (path p b)) :
      central s p A := by
    simp only [centralFaces,Set.mem_insert_iff,Set.mem_singleton_iff] at pt
    rcases pt with rfl|rfl|rfl|rfl
    · refine ⟨?_,lo,hi.ext (by linarith)⟩
      intro z hz
      have q := abs_add_le (z.1-p.1) p.1
      rw [sub_add_cancel] at q
      linarith [belt' z hz]
    · exact ⟨fun z hz => (top z hz).trans (by norm_num),left.ext (by linarith),right⟩
    · exact ⟨fun z hz => (k1 z hz).trans fine,high1.ext (by linarith),low1.ext gap⟩
    · exact ⟨fun z hz => (k2 z hz).trans fine,high2.ext (by linarith),low2.ext (by linarith)⟩
  refine ⟨b,⟨⟨axes_std,path.marked _ ?_,path.marked _ ?_,hi.over (left.ext px.le),
    hi.over (high1.ext pb.le),hi.over high2,low2.over high1,low1.over left,
    low2.over (left.ext neg.le)⟩,top_disjoint pos sm,bot_disjoint pos sm p,
    cross_disjoint pos sm xr px.le,fun A ha j => ⟨(all A ha).off_top pos sm j,
    (all A ha).off_bot pos sm xr j⟩⟩,all⟩
  · rw [sub_zero]
    simpa only [←pow_mul] using l
  · rw [←neg_sub]
    simp [sq2,dot2,←pow_mul] at r ⊢
    linarith

end VertexDecision.Lock.Plate
