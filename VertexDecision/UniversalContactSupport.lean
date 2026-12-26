import VertexDecision.UniversalContactPoints
import VertexDecision.UniversalWriteSocket
import VertexDecision.Key

noncomputable section
namespace VertexDecision.Ten.Contact
open Flare End

variable {d δ j t s : ℝ} {S : Set V2}

open UniversalWrite

variable {u v p q n : V2}

theorem comparison_support (a : Range d δ) (slope : |j| ≤ 1) (small : |t| ≤ 2*δ^2) :
    ∀ x ∈ Set.range (comparisonPlate d δ j t), x.2 - j*x.1 ≤ 23/8+t := by
  obtain ⟨_,u,v⟩ := comparison_marks d δ j t
  rintro _ ⟨i,rfl⟩
  by_cases l : 6 = i
  · subst i
    rw [u]
    norm_num
    linarith
  by_cases r : 7 = i
  · subst i
    rw [v]
    norm_num
    linarith
  have w := (comparison_certified a slope small).strict.turns 6 i l
    (show (6:Fin 10)+1 ≠ i by exact r)
  rw [show (6:Fin 10)+1=7 by decide,u,v] at w
  simp only [Plane.det,Prod.fst_sub,Prod.snd_sub] at w
  linarith only [w]

theorem tether_peak (a : Range d δ) :
    ∀ x ∈ Set.range (tipPlate d δ), x = (0,23/8-δ) ∨ x.2 < 23/8-δ := by
  obtain ⟨_,_,_,r,o,l⟩ := tether_marks d δ
  rintro _ ⟨i,rfl⟩
  by_cases h : 6 = i
  · subst i
    exact .inl o
  right
  by_cases w : 5 = i
  · subst i
    rw [r]
    norm_num
    linarith only [a.low]
  by_cases z : 7 = i
  · subst i
    rw [l]
    norm_num
    linarith only [a.low]
  have t : Strict (tipPlate d δ) := (pointed_strict a).1
  have b := t.turns 5 i w (show (5:Fin 9)+1 ≠ i from h)
  have c := t.turns 6 i h (show (6:Fin 9)+1 ≠ i from z)
  rw [show (5:Fin 9)+1=6 by decide,r,o] at b
  rw [show (6:Fin 9)+1=7 by decide,o,l] at c
  simp only [Plane.det,Prod.fst_sub,Prod.snd_sub] at b c
  linarith only [b,c]

def centered (p u v : V2) (r : ℝ) : V2 → V2 :=
  Lock.Plate.world (p-r • v) u v

theorem center_rigid (ax : Slide.Axes u v) (p : V2) (r : ℝ) (x y : V2) :
    sq2 (centered p u v r x - centered p u v r y) = sq2 (x-y) :=
  Lock.Plate.world_dist ax x y

def compareAt (d δ j t : ℝ) (p u v : V2) :=
  centered p u v (23/8+t) '' Set.range (comparisonPlate d δ j t)

def tipAt (d δ : ℝ) (p u v : V2) :=
  centered p u v (23/8-δ) '' Set.range (tipPlate d δ)

theorem comparison_bound (a : Range d δ) (slope : |j| ≤ 1) (small : |t| ≤ 2*δ^2)
    (p : V2) (h : dot2 n u = -j) (k : dot2 n v = 1) :
    ∀ x ∈ compareAt d δ j t p u v, dot2 n x ≤ dot2 n p := by
  rintro _ ⟨x,hx,rfl⟩
  have l := comparison_support a slope small x hx
  have eq : dot2 n (centered p u v (23/8+t) x) =
      dot2 n p + x.1*dot2 n u + (x.2-(23/8+t))*dot2 n v := by
    simp [centered,Lock.Plate.world,Lock.place,dot2]
    ring
  rw [eq,h,k]
  linarith only [l]

theorem comparison_spread (a : Range d δ) (slope : |j| ≤ 1) {t' : ℝ}
    (small : |t| ≤ 2*δ^2) (small' : |t'| ≤ 2*δ^2) (ax : Slide.Axes u v)
    (gap : dot2 (v-j • u) p ≤ dot2 (v-j • u) q) :
    Spread (compareAt d δ j t p u v) (compareAt d δ j t' q (-u) (-v)) 0 v := by
  obtain ⟨i,k,e⟩ := ax
  have h : dot2 (v-j • u) u = -j := by
    simp [dot2,sq2] at i e ⊢
    linear_combination e - j*i
  have b : dot2 (v-j • u) v = 1 := by
    simp [dot2,sq2] at k e ⊢
    linear_combination k - j*e
  refine ⟨v-j • u,dot2 (v-j • u) p,by rw [b]; simp [dot2],
    comparison_bound a slope small p h b,?_⟩
  intro z hz
  have w := comparison_bound (n:=-(v-j • u)) a slope small' q (u:=-u) (v:=-v)
    (by simp [dot2] at h ⊢; linarith only [h]) (by simp [dot2] at b ⊢; linarith only [b]) z hz
  exact gap.trans (by simp [dot2] at w ⊢; linarith only [w])

end VertexDecision.Ten.Contact
