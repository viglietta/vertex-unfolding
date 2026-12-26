import VertexDecision.UniversalRegularSleeve

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

variable {δ : ℝ} {a b c e : Option Bool} {x y z : V2}

open Ten Branches
open Narrow (signX)
variable {L : ℝ} {j : Bool}

def inverse (L : ℝ) (j : Bool) (z : V2) :=
  (signX j (10*L*z.1),10*L*(z.2+7/8))

def localFace (L : ℝ) (j : Bool) (b c e : Mode) :=
  inverse L j '' region (1/(10*L)) (some j) b c e

theorem inverse_right (p : 0 < L) (j : Bool) (z : V2) :
    mouth (1/(10*L)) j (inverse L j z) = z := by
  cases j <;> ext <;> simp [inverse,mouth,signX] <;> field_simp <;> ring

theorem inverse_left (p : 0 < L) (j : Bool) (z : V2) :
    inverse L j (mouth (1/(10*L)) j z) = z := by
  cases j <;> ext <;> simp [inverse,mouth,signX] <;> field_simp <;> ring

theorem small (big : 40000 ≤ L) : Small (1/(10*L)) :=
  ⟨by have : 0 < L := by linarith
      positivity, by
    have : 0 < L := by linarith
    field_simp
    linarith⟩

theorem supported (big : 40000 ≤ L) (h : z ∈ region (1/(10*L)) (some j) b c e) :
    11/20/L*|(inverse L j z).1| ≤ (inverse L j z).2 ∧
    -9/20 ≤ 17/20/L*(inverse L j z).1 + (inverse L j z).2 := by
  have p : 0 < L := by linarith
  by_cases u : z ∈ part (1/(10*L)) (some j)
  · simp only [part,List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl|rfl <;> cases j <;>
      norm_num [inverse,Narrow.side,Narrow.profile,signX,Fin.reduceSub,abs_mul,abs_of_pos p] <;>
      (try field_simp) <;> constructor <;> linarith
  obtain ⟨a,b',c'⟩ := behind (small big) h u
  have g := mul_le_mul_of_nonneg_left c' p.le
  have r : |z.1| ≤ 7/8 := abs_le.mpr ⟨by linarith,b'⟩
  cases j <;> simp [inverse,signX,abs_mul,abs_of_pos p] <;>
    constructor <;> field_simp <;> nlinarith only [g,a,b',p,r,big,c']

theorem roof (big : 40000 ≤ L) : Opening.Roof L (localFace L j b c e) := by
  constructor
  · exact ⟨_,marked _ _ _ _ _,by cases j <;> ext <;> norm_num [pin,inverse,signX]⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (supported big hz).1
  rintro _ ⟨z,hz,rfl⟩
  exact (supported big hz).2

end VertexDecision.Universal.Regular
