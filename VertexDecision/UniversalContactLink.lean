import VertexDecision.UniversalContactSupport
import VertexDecision.UniversalWriteClear
import VertexDecision.LinkPlate

noncomputable section
namespace VertexDecision.Ten.Contact
open Flare End

variable {d δ j t s : ℝ} {S : Set V2}

open Lock Lock.Plate
open UniversalWrite (hull_heights hull_depth)
variable {h : ℝ} {p b v z : V2} {A B : Set V2}

def peak (n p : V2) (A : Set V2) :=
  p ∈ A ∧ ∀ z ∈ A, z = p ∨ dot2 n z < dot2 n p

theorem peak_hull {n : V2} (w : peak n p A) : peak n p (convexHull ℝ A) := by
  let T : Set V2 := {z | z = p ∨ dot2 n z < dot2 n p}
  have cv : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    have eq : dot2 n (a • x + b • y) = a*dot2 n x+b*dot2 n y := by simp [dot2]; ring
    rcases ha.eq_or_lt with rfl|i
    · rw [zero_add] at hab
      simpa [hab] using hy
    rcases hb.eq_or_lt with rfl|j
    · rw [add_zero] at hab
      simpa [hab] using hx
    have v : dot2 n p = a*dot2 n p + b*dot2 n p := by rw [← add_mul,hab,one_mul]
    have u : dot2 n x ≤ dot2 n p := hx.elim (fun h => le_of_eq (by rw [h])) le_of_lt
    have l : dot2 n y ≤ dot2 n p := hy.elim (fun h => le_of_eq (by rw [h])) le_of_lt
    rcases hx with h|h
    · rcases hy with k|k
      · left
        rw [h,k,← add_smul,hab,one_smul]
      right
      exact eq.trans_lt ((add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left u ha)
        (mul_lt_mul_of_pos_left k j)).trans_eq v.symm)
    right
    exact eq.trans_lt ((add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h i)
      (mul_le_mul_of_nonneg_left l hb)).trans_eq v.symm)
  exact ⟨subset_convexHull _ _ w.1,fun _ e => convexHull_min (s:=A) (fun x hx => w.2 x hx) cv e⟩

theorem one_pin {n : V2} (w : peak n p A) (e : p ∈ B) (u : ∀ z ∈ B, dot2 n p ≤ dot2 n z) :
    convexHull ℝ A ∩ convexHull ℝ B = {p} := by
  have bound : ∀ z ∈ B, dot2 (-n) z ≤ -(dot2 n p) := by
    intro z hz
    have b := u _ hz
    simp [dot2] at b ⊢
    linarith only [b]
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨subset_convexHull _ _ w.1,subset_convexHull _ _ e⟩)
  rintro x ⟨a,b⟩
  rcases (peak_hull w).2 x a with h|h
  · exact h
  have g := UniversalWrite.hull_bound bound b
  simp [dot2] at h g
  linarith only [h,g]

theorem tip_pin (d δ : ℝ) (p u v : V2) : p ∈ tipAt d δ p u v := by
  refine ⟨_,Set.mem_range_self 6,?_⟩
  rw [(tether_marks d δ).2.2.2.2.1]
  ext <;> simp [centered,world,place]

theorem tip_peak (a : Range d δ) (p : V2) : peak N p (tipAt d δ p E N) := by
  refine ⟨tip_pin _ _ _ _ _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rcases tether_peak a x hx with rfl|e
  · left; ext <;> simp [centered,world,place,E,N]
  right
  simp [centered,world,place,E,N,dot2]
  linarith only [e]

theorem tip_trough (a : Range d δ) : peak (-N) 0 (tipAt d δ 0 (-E) (-N)) := by
  refine ⟨tip_pin _ _ _ _ _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rcases tether_peak a x hx with rfl|e
  · left; ext <;> simp [centered,world,place,E,N]
  right
  simp [centered,world,place,E,N,dot2]
  linarith only [e]

theorem rod_pins (p b : V2) (h : ℝ) :
    p ∈ placed p b h ∧ b ∈ placed p b h := by
  constructor
  · refine ⟨0,by simp [outline,Plate.corners],?_⟩
    simp [path,footpath,place]
  refine ⟨E,by simp [outline,Plate.corners,Plate.link],?_⟩
  simp [path,footpath,place,E]

theorem rod_peak (hd : 0 < δ) (x : |(b-p).1-δ| ≤ δ/10) (y : |(b-p).2-δ| ≤ δ/10)
    (small : |h| ≤ 1/10) : peak N b (placed p b h) := by
  refine ⟨(rod_pins p b h).2,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  by_cases e : z = E
  · subst z
    left
    simp [path,footpath,place,E]
  right
  let v := b-p
  obtain ⟨xl,xr⟩ := abs_le.mp x
  obtain ⟨yl,yr⟩ := abs_le.mp y
  have x1 : |h*v.1| ≤ 11/100*δ := by
    rw [abs_mul,abs_of_pos (show 0 < v.1 by unfold v; linarith)]
    unfold v
    nlinarith
  have y1 : |h*v.2| ≤ 11/100*δ := by
    rw [abs_mul,abs_of_pos (show 0 < v.2 by unfold v; linarith)]
    unfold v
    nlinarith
  obtain ⟨l,r⟩ := abs_le.mp x1
  obtain ⟨l',r'⟩ := abs_le.mp y1
  have k : (footpath v z).2 < v.2 := by
    change v.1-δ ≤ _ at xr
    change _ ≤ v.1-δ at xl
    change v.2-δ ≤ _ at yr
    change _ ≤ v.2-δ at yl
    simp only [outline,Plate.corners,Set.mem_ofPred_eq,Plate.link,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals try exact (e rfl).elim
    all_goals simp only [footpath,place,perp,next,E,lower,upper,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Prod.fst_zero,Prod.snd_zero]
    all_goals linarith only [hd,xl,xr,yl,yr,l,r,l',r']
  change (footpath (b-p) z).2 < (b-p).2 at k
  simp only [Prod.snd_sub] at k
  simp [dot2,N,path]
  linarith only [k]

end VertexDecision.Ten.Contact
