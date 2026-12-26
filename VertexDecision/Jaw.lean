import VertexDecision.Pickup

noncomputable section
namespace VertexDecision.Lock.Plate
open Flare

variable {s r : ℝ} {p z q : V2} {u f : Bool} {A B : Set V2}

def hand (f : Bool) : ℝ := if f then -1 else 1
def neck (u : Bool) : ℝ := if u then 1 else 1/10000000
def crown (u : Bool) : ℝ := if u then 1/2 else 1

def jawPose (p : V2) (f : Bool) := stand p (hand f • N) ((-hand f) • E) 0
def jaw (s : ℝ) (p : V2) (u f : Bool) :=
  jawPose p f '' corners (station s true (.jaw u f))

theorem jaw_tips (s : ℝ) (p : V2) (u f : Bool) :
    p ∈ jaw s p u f ∧ p + ((hand f,-2) : V2) ∈ jaw s p u f ∧
    p + ((hand f*neck u,crown u) : V2) ∈ jaw s p u f := by
  let a : V2 := (-5*hand f,5)
  let b : V2 := (0,15/2)
  let c : V2 := (5/2*hand f*crown u, 5/2*(3-neck u))
  have pts : b ∈ front s (.jaw u f) ∧ a ∈ front s (.jaw u f) ∧ c ∈ front s (.jaw u f) := by
    cases u <;> cases f <;> norm_num [a,b,c,hand,neck,crown,front,tip]
  have incl (z : V2) (hz : z ∈ front s (.jaw u f)) : z ∈ corners (station s true (.jaw u f)) :=
    by simp [corners,station,hz]
  refine ⟨⟨_,incl b pts.1,?_⟩,⟨_,incl a pts.2.1,?_⟩,⟨_,incl c pts.2.2,?_⟩⟩
  all_goals
    cases f <;> apply Prod.ext <;> simp [a,b,c,jawPose,stand,world,place,hand,E,N] <;> ring

theorem jaw_open (s : ℝ) (p : V2) (u f : Bool) :
    (interior (convexHull ℝ (jaw s p u f))).Nonempty := by
  obtain ⟨i,j,k⟩ := jaw_tips s p u f
  apply volume i j k
  cases f <;> cases u <;> norm_num [Plane.det,hand,neck,crown]

theorem hull_three {x y : V2} (i : p ∈ A) (j : p+x ∈ A) (k : p+y ∈ A)
    {α β : ℝ} (a : 0 ≤ α) (b : 0 ≤ β) (sum : α+β ≤ 1) :
    p+(α • x + β • y) ∈ convexHull ℝ A := by
  rcases eq_or_lt_of_le (add_nonneg a b) with zero|pos
  · rw [show α=0 by linarith,show β=0 by linarith,zero_smul,zero_smul,add_zero,add_zero]
    exact subset_convexHull ℝ _ i
  have c := convex_convexHull ℝ A
  have t := c (subset_convexHull ℝ _ j) (subset_convexHull ℝ _ k)
    (div_nonneg a pos.le) (div_nonneg b pos.le)
    (by rw [←add_div,div_self pos.ne'])
  convert c (subset_convexHull ℝ _ i) t (sub_nonneg.mpr sum) pos.le (by ring) using 1
  apply Prod.ext <;> simp <;> field_simp <;> ring

theorem in_jaws (s : ℝ) (p : V2) (u : Bool) (x : Socket.jaws (neck u) (crown u) z) :
    ∃ f : Bool, p+z ∈ convexHull ℝ (jaw s p u f) := by
  obtain ⟨w,α,β,hw,a,b,t,rfl⟩ := x
  obtain ⟨f,rfl⟩ : ∃ f, hand f = w := by
    rcases hw with rfl|rfl
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  obtain ⟨i,j,k⟩ := jaw_tips s p u f
  exact ⟨f,hull_three i j k a b t⟩

theorem jaws_exclude (s : ℝ) (p : V2) (u : Bool)
    (vol : (interior (convexHull ℝ A)).Nonempty)
    (ap : ∀ f : Bool, Apart A (jaw s p u f)) (pt : p+z ∈ interior (convexHull ℝ A)) :
    ¬ Socket.jaws (neck u) (crown u) z := by
  intro x
  obtain ⟨f,h⟩ := in_jaws s p u x
  exact (split (ap f) vol (jaw_open s p u f)).excludes h pt

def beamOwner (i : Fin 5) : Label := if i.val % 2 = 0 then .single else .double
def beamFoot (i : Fin 5) : Label := if i.val = 2 then .single else .plain
def beamCenter (i : Fin 5) : V2 := (2*(i.val:ℝ)-4,-8)

def rail (s : ℝ) (i : Fin 5) :=
  tile s (beamCenter i) E N (beamFoot i) (beamOwner i) .plain (beamOwner i)

theorem beam_allowed (i : Fin 5) :
    Allowed (beamFoot i) (beamOwner i) .plain (beamOwner i) := by
  fin_cases i <;> unfold Allowed <;> decide

theorem rail_corners (s : ℝ) (i : Fin 5) :
    beamCenter i + E ∈ rail s i ∧ beamCenter i - E ∈ rail s i := by
  have active (x : Label) : (0:V2) ∈ piece s (beamOwner i) x := by
    unfold beamOwner
    split <;> simp [piece,rear]
  have r : turn 0 ∈ corners (ordinary s (beamFoot i) (beamOwner i) .plain (beamOwner i)) := by
    simp only [corners,Set.mem_ofPred_eq,ordinary,List.mem_append]
    exact .inl (.inl (.inr (List.mem_map.mpr ⟨_,active _,rfl⟩)))
  have l : turn (turn (turn 0)) ∈ corners (ordinary s (beamFoot i) (beamOwner i) .plain (beamOwner i)) := by
    simp only [corners,Set.mem_ofPred_eq,ordinary,List.mem_append]
    exact .inr (List.mem_map.mpr ⟨_,active _,rfl⟩)
  refine ⟨⟨_,r,?_⟩,⟨_,l,?_⟩⟩
  all_goals apply Prod.ext <;> simp [keyMap,turn,world,place,E,N] <;> ring

theorem in_beam (s : ℝ) (x : Socket.beam z) : ∃ i, z ∈ convexHull ℝ (rail s i) := by
  obtain ⟨eq,small⟩ := x
  obtain ⟨l,r⟩ := abs_le.mp small
  obtain ⟨i,near⟩ : ∃ i : Fin 5, |z.1-(beamCenter i).1| ≤ 1 := by
    by_cases a : z.1 ≤ -3
    · exact ⟨0,by norm_num [beamCenter,abs_le]; constructor <;> linarith⟩
    by_cases b : z.1 ≤ -1
    · exact ⟨1,by norm_num [beamCenter,abs_le]; constructor <;> linarith⟩
    by_cases c : z.1 ≤ 1
    · exact ⟨2,by norm_num [beamCenter,abs_le]; constructor <;> linarith⟩
    by_cases d : z.1 ≤ 3
    · exact ⟨3,by norm_num [beamCenter,abs_le]; constructor <;> linarith⟩
    exact ⟨4,by norm_num [beamCenter,abs_le]; constructor <;> linarith⟩
  obtain ⟨hi,lo⟩ := rail_corners s i
  obtain ⟨t,m⟩ := abs_le.mp near
  let a := (1+(z.1-(beamCenter i).1))/2
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ 1-a := by unfold a; linarith
  refine ⟨i,?_⟩
  convert (convex_convexHull ℝ _) (subset_convexHull ℝ _ hi) (subset_convexHull ℝ _ lo)
    ha hb (by ring) using 1
  apply Prod.ext <;> simp [a,E,beamCenter,eq] <;> ring

theorem beam_exclude (s : ℝ) (vol : (interior (convexHull ℝ A)).Nonempty)
    (ap : ∀ i, Apart A (rail s i)) (pt : z ∈ interior (convexHull ℝ A)) : ¬ Socket.beam z := by
  intro x
  obtain ⟨i,h⟩ := in_beam s x
  exact (split (ap i) vol (tile_open s _ axes_std _ _ _ _)).excludes h pt

end VertexDecision.Lock.Plate
