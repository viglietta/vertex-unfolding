import VertexDecision.TenRows

noncomputable section
namespace VertexDecision.Ten.Shape
open Flare

abbrev Data := ℤ × ℤ × ℤ

def Udata : Fin 9 → Data
  | 0 => (-998040000,-25000000,0)
  | 1 => (0,0,0)
  | 2 => (300000000,6000000,0)
  | 3 => (2999840000,10000000,0)
  | 4 => (3399840000,10000000,8000000)
  | 5 => (4999840000,10000000,0)
  | 6 => (3000161000,-1195399984,0)
  | 7 => (1000000000,-2400000000,0)
  | 8 => (-1077040000,-2000000000,0)

def Vdata : Fin 8 → Data
  | 0 => (-998040000,-25000000,0)
  | 1 => (0,0,0)
  | 2 => (300000000,0,-6000000)
  | 3 => (3000000000,0,-2000000000)
  | 4 => (3400000000,0,-2400000000)
  | 5 => (5000000000,-74000000,0)
  | 6 => (1000000000,-2400000000,0)
  | 7 => (-1077040000,-2000000000,0)

variable {n : ℕ} [NeZero n]

def point (M : Fin n → Data) (r : ℝ) (i : Fin n) : V2 :=
  ((M i).1/1000000000, ((M i).2.1+r*(M i).2.2)/1000000000)

abbrev U := point Udata
abbrev V := point Vdata

def area (M : Fin n → Data) (i j : Fin n) : ℤ :=
  ((M (i+1)).1-(M i).1)*((M j).2.1-(M i).2.1) -
  ((M (i+1)).2.1-(M i).2.1)*((M j).1-(M i).1)

def delta (M : Fin n → Data) (i j : Fin n) : ℤ :=
  ((M (i+1)).1-(M i).1)*((M j).2.2-(M i).2.2) -
  ((M (i+1)).2.2-(M i).2.2)*((M j).1-(M i).1)

def Clockwise (f : Fin n → V2) : Prop :=
  ∀ i j, i ≠ j → i+1 ≠ j → Plane.det (f (i+1)-f i) (f j-f i) < 0

theorem turns {M : Fin n → Data} {r : ℝ}
    (pos : 0 < r) (hi : r ≤ 1/20000)
    (table : ∀ i j, i ≠ j → i+1 ≠ j →
      area M i j ≤ 0 ∧ 20000*area M i j+delta M i j < 0) :
    Clockwise (point M r) := by
  intro i j a b
  have l : (area M i j : ℝ) ≤ 0 := by exact_mod_cast (table i j a b).1
  have h : 20000*(area M i j : ℝ)+delta M i j < 0 := by exact_mod_cast (table i j a b).2
  have e : (area M i j : ℝ)+r*delta M i j < 0 := by
    linarith only [mul_neg_of_pos_of_neg pos h,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-20000*r by linarith only [hi]) l]
  unfold area delta at e
  push_cast at e
  simp only [point,Plane.det,Prod.fst_sub,Prod.snd_sub]
  linarith only [e]

omit [NeZero n] in
theorem distinct {M : Fin n → Data} (r : ℝ)
    (table : ∀ i j, (M i).1 = (M j).1 → i = j) :
    Function.Injective (point M r) := by
  intro i j eq
  have h := congrArg Prod.fst eq
  simp only [point] at h
  apply table
  have e : ((M i).1:ℝ) = (M j).1 := by linarith only [h]
  exact_mod_cast e

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem U_clockwise {r : ℝ} (pos : 0 < r) (hi : r ≤ 1/20000) :
    Clockwise (U r) := turns pos hi (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem V_clockwise {r : ℝ} (pos : 0 < r) (hi : r ≤ 1/20000) :
    Clockwise (V r) := turns pos hi (by decide)

theorem U_injective (r : ℝ) : Function.Injective (U r) :=
  distinct r (by decide)

theorem V_injective (r : ℝ) : Function.Injective (V r) :=
  distinct r (by decide)

theorem arities (r : ℝ) :
    (Set.range (U r)).ncard = 9 ∧ (Set.range (V r)).ncard = 8 := by
  rw [Set.ncard_range_of_injective (U_injective r),
      Set.ncard_range_of_injective (V_injective r)]
  simp

def Extreme (S : Set V2) : Prop := ∀ p ∈ S, p ∉ convexHull ℝ (S \ {p})

theorem extreme {f : Fin n → V2} (h : Clockwise f)
    (cycle : ∀ i : Fin n, ∃ k : Fin n, k+1=i ∧ k ≠ i+1) : Extreme (Set.range f) := by
  rintro _ ⟨i,rfl⟩
  obtain ⟨k,prev,ne⟩ := cycle i
  let u : V2 := ((f k).2-(f (i+1)).2, (f (i+1)).1-(f k).1)
  have sup (j : Fin n) (diff : i ≠ j) : dot2 u (f j) < dot2 u (f i) := by
    have l (e : k ≠ j) := h k j e (by rw [prev]; exact diff)
    rw [prev] at l
    by_cases ej : k = j
    · subst j
      have g := h i k diff ne.symm
      simp only [Plane.det,dot2,u,Prod.fst_sub,Prod.snd_sub] at g ⊢
      linarith only [g]
    have g := l ej
    by_cases hj : i+1=j
    · subst j
      simp only [Plane.det,dot2,u,Prod.fst_sub,Prod.snd_sub] at g ⊢
      linarith only [g]
    have b := h i j diff hj
    simp only [Plane.det,dot2,u,Prod.fst_sub,Prod.snd_sub] at b g ⊢
    linarith only [g,b]
  have lin : IsLinearMap ℝ (dot2 u) := by
    constructor
    · intro a b
      simp [dot2]
      ring
    intro a b
    simp [dot2]
    ring
  have cut : convexHull ℝ (Set.range f \ {f i}) ⊆ {x | dot2 u x < dot2 u (f i)} := by
    apply convexHull_min _ (convex_halfSpace_lt lin _)
    rintro _ ⟨⟨j,rfl⟩,e⟩
    exact sup j (fun eq => e (by rw [eq]; exact Set.mem_singleton _))
  exact fun z => (lt_irrefl (dot2 u (f i)) (cut z))

theorem U_extreme {r : ℝ} (pos : 0 < r) (hi : r ≤ 1/20000) :
    Extreme (Set.range (U r)) := extreme (U_clockwise pos hi) (by decide)

theorem V_extreme {r : ℝ} (pos : 0 < r) (hi : r ≤ 1/20000) :
    Extreme (Set.range (V r)) := extreme (V_clockwise pos hi) (by decide)

theorem pins (r : ℝ) (m : ℕ) :
    U r 0 = Narrow.d ∧ U r 1 = 0 ∧ U r 3 = anchor r m (m+1) ∧
    U r 5 = changedTip ∧ U r 8 = Narrow.w ∧
    V r 0 = Narrow.d ∧ V r 1 = 0 ∧ V r 3 = anchor r m (m+2) ∧
    V r 5 = Narrow.tipCorner ∧ V r 7 = Narrow.w := by
  norm_num [U,V,point,Udata,Vdata,Narrow.d,Narrow.w,Narrow.tipCorner,
    anchor,changedTip,Prod.ext_iff]
  ring

theorem extra_vertex (r : ℝ) :
    U r 6 = (1/2:ℝ) • (U r 5+U r 7) +
      (1/10000:ℝ) • (-((U r 7).2-(U r 5).2), (U r 7).1-(U r 5).1) := by
  apply Prod.ext <;> norm_num [U,point,Udata]

end VertexDecision.Ten.Shape
