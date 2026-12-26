import VertexDecision.UniversalContactRead
import VertexDecision.UniversalContactTether

noncomputable section
namespace VertexDecision.Ten.Contact
open Flare End

variable {d δ j t s : ℝ} {S : Set V2}

open Lock Lock.Plate

variable {u v p q : V2} {h : ℝ}

def rear (p v : V2) (t : ℝ) := p-(23/8+t) • v

def compareCore (j t : ℝ) (p u v : V2) : List V2 :=
  [rear p v t,p-(1/10:ℝ) • (u+j • v),p+(1/10:ℝ) • (u+j • v),p-(2:ℝ) • v]

def tipCore (s : ℝ) (p u v : V2) : List V2 :=
  [rear p v (-(s^2)),p,p+(1/2:ℝ) • (u-s • v),p+(1/2:ℝ) • (-u-s • v)]

def lengthVec (s : ℝ) : V2 := (s^2,-s^2)

def linkCore (s : ℝ) : List V2 := [0,lengthVec s]

def shortLink (s h : ℝ) := placed 0 (lengthVec s) h

theorem compare_rear (d δ j t : ℝ) (p u v : V2) :
    rear p v t ∈ compareAt d δ j t p u v := by
  refine ⟨_,Set.mem_range_self 2,?_⟩
  rw [(comparison_marks d δ j t).1]
  simp [centered,rear,world,place]

theorem tip_rear (d δ : ℝ) (p u v : V2) : rear p v (-δ) ∈ tipAt d δ p u v := by
  refine ⟨_,Set.mem_range_self 2,?_⟩
  rw [(tether_marks d δ).2.1]
  simp [centered,rear,world,place,sub_eq_add_neg]

theorem compare_keeps (a : Range d δ) (j : ℝ) (small : |t| ≤ 2*δ^2) (ax : Slide.Axes u v) (p : V2) :
    ∀ z ∈ compareCore j t p u v, z ∈ convexHull ℝ (compareAt d δ j t p u v) := by
  obtain ⟨l,r,_,b⟩ := compare_pts a j small ax p
  intro z hz
  simp only [compareCore,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact subset_convexHull _ _ (compare_rear _ _ _ _ _ _ _)
  · exact l
  · exact r
  exact b

theorem tip_keeps (a : Range d (s^2)) (pos : 0 < s) (small : s ≤ 1/1000000000)
    (ax : Slide.Axes u v) (p : V2) :
    ∀ z ∈ tipCore s p u v, z ∈ convexHull ℝ (tipAt d (s^2) p u v) := by
  obtain ⟨o,r,l⟩ := tip_pts a pos small ax p
  intro z hz
  simp only [tipCore,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact subset_convexHull _ _ (tip_rear _ _ _ _ _)
  · exact o
  · exact r
  exact l

theorem short_pins (s h : ℝ) : ∀ z ∈ linkCore s, z ∈ shortLink s h := by
  intro z hz
  simp only [linkCore,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact (rod_pins _ _ _).1
  exact (rod_pins _ _ _).2

theorem length_vec (s : ℝ) : sq2 (lengthVec s) = 2*s^4 := by
  simp [lengthVec,sq2,dot2]
  ring

theorem short_metric (s : ℝ) {p b : V2} (e : sq2 (b-p) = 2*s^4) (x y : V2) :
    sq2 (path p b x - path p b y) =
      sq2 (path 0 (lengthVec s) x - path 0 (lengthVec s) y) := by
  have f (p b : V2) : sq2 (path p b x - path p b y) = sq2 (b-p)*sq2 (x-y) := by
    simp [path,footpath,place,sq2,dot2,perp]
    ring
  rw [f,f,e,sub_zero,length_vec]

theorem short_model (s h : ℝ) : marked s h 0 (lengthVec s) (path 0 (lengthVec s)) :=
  path.marked _ (by rw [sub_zero,length_vec])

end VertexDecision.Ten.Contact
