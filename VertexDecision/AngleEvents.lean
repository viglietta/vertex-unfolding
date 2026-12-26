import VertexDecision.AngleIntervals
import VertexDecision.RationalTilt

namespace VertexDecision.DiskSection.Angle
open Flare DiskArms Tilt

def intercept (p : P3) (t : ℚ) := p.2.1 - t*p.2.2
def atAngle (p : P3) (t k : ℚ) := k*p.1 + intercept p t
def cross (p q : P3) (t : ℚ) := (intercept q t - intercept p t)/(p.1-q.1)
def split (q i : ℚ) := (2*i-q-1)/(2*q) + 1/(2*q)

theorem split_cast (q i : ℚ) : (split q i:ℝ) = barrier q i := by simp [split,barrier,center]

theorem atAngle_cast (p : P3) (t k : ℚ) :
    (atAngle p t k:ℝ) = (divider k t).atPt (real3 p) := by
  simp [atAngle,intercept,divider,Sections.Form.atPt,real3]
  ring

theorem keeps_lt {s : Finset ℚ} {a : ℝ} {b : ℚ} (k : Keeps s a b) {p q : P3} {t : ℚ}
    (h : cross p q t ∈ s)
    (lt : (divider a t).atPt (real3 p) < (divider a t).atPt (real3 q)) :
    atAngle p t b < atAngle q t b := by
  let x := (p.1:ℝ)-q.1
  let y := (intercept q t:ℝ)-(intercept p t:ℝ)
  have w : (cross p q t:ℝ) = y / x := by simp [cross,x,y]
  have c := k _ h
  rw [w] at c
  have d : a*x < y := by
    simp [x,y,intercept,divider,Sections.Form.atPt,real3] at lt ⊢
    linarith
  have e : (b:ℝ)*x < y := by
    rcases lt_trichotomy x 0 with m|m|m
    · exact (div_lt_iff_of_neg m).mp (c.1.mp ((div_lt_iff_of_neg m).mpr d))
    · rw [m,mul_zero] at d ⊢; assumption
    exact (lt_div_iff₀ m).mp (c.2.mp ((lt_div_iff₀ m).mpr d))
  have z : (atAngle p t b:ℝ) < atAngle q t b := by
    simp only [x,y,atAngle,Rat.cast_add,Rat.cast_mul] at e ⊢
    linarith
  exact_mod_cast z

variable {D : Type} [Fintype D]

def count (D : Type) [Fintype D] : ℚ := Fintype.card D + (1:ℚ)
def limit (D : Type) [Fintype D] (m : ℚ) : ℚ := 1/(120*m*count D)

theorem count_cast (D : Type) [Fintype D] : (count D:ℝ) = slots D := by simp [count,slots]

abbrev Entry (D : Type) [Fintype D] := D × D × Fin 3 × Fin 3 × Option (Fin (Fintype.card D+1))

def event (u : D → Fin 3 → P3) (e : Entry D) : ℚ :=
  cross (u e.1 e.2.2.1) (u e.2.1 e.2.2.2.1) (e.2.2.2.2.elim 0 (fun i => split (count D) (i.val+1)))

def events (m : ℚ) (u : D → Fin 3 → P3) :=
  insert (limit D m) (insert (-limit D m) (Finset.univ.image (event u)))

theorem start_mem (m : ℚ) (u : D → Fin 3 → P3) (x y : D) :
    cross (u x 0) (u y 0) 0 ∈ events m u :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨(x,y,0,0,none),Finset.mem_univ _,rfl⟩))

theorem split_mem (m : ℚ) (u : D → Fin 3 → P3) (x y : D) (a b : Fin 3) {i : ℕ}
    (h : i ≤ Fintype.card D) :
    cross (u x a) (u y b) (split (count D) (i+1)) ∈ events m u :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨(x,y,a,b,some ⟨i,Nat.lt_succ_of_le h⟩),Finset.mem_univ _,rfl⟩))

theorem trial_count (m : ℚ) (u : D → Fin 3 → P3) :
    (samples (events m u)).card ≤
      2*(Fintype.card D*(Fintype.card D*(3*(3*(Fintype.card D+1+1))))+1+1) := by
  apply (sample_card _).trans
  apply Nat.mul_le_mul_left
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  apply Finset.card_image_le.trans
  rw [Finset.card_univ]
  simp [Entry,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]

end VertexDecision.DiskSection.Angle
