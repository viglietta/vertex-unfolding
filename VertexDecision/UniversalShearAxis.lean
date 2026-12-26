import VertexDecision.UniversalWideTimeRaw

noncomputable section
namespace VertexDecision.Universal.Shear
open Flare Cap Cap.Pins Tilt Scan

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K R : Type} {A : Pins U K R} {P Q : A.Ancestry} {C M : R → P2}
    {n : ℕ} {z : U → ℝ}

def bits (n : ℕ) := 4*n+3
def bound (n : ℕ) := (2:ℚ)^bits n

theorem bits_le (n : ℕ) : n ≤ bits n := by unfold bits; omega

theorem bound_size (n : ℕ) : SmallRat (bits n) (bound n : ℝ) := by
  simpa only [bound,Rat.cast_pow,Rat.cast_ofNat,one_mul] using SmallRat.two.pow (bits n)

theorem bound_large (n : ℕ) : 1 < bound n := by
  exact one_lt_pow₀ (by norm_num : (1:ℚ) < 2) (by unfold bits; omega)

theorem slope_bound {x y : V2} (a : SmallRat2 n x) (b : SmallRat2 n y) :
    |slope (x-y)| < (bound n:ℝ) := by
  have v := ((a.2.sub b.2).div (a.1.sub b.1)).le
  have k : n+n+1+(n+n+1) < bits n := by unfold bits; omega
  rw [bound,Rat.cast_pow,Rat.cast_ofNat]
  exact v.trans_lt (pow_lt_pow_right₀ (by norm_num) k)

def vector (A : Pins U K R) (Y : R → V2) (p : R) : V2 :=
  let l := Y (A.along.symm p)
  let r := Y (A.along p)
  (r.2-l.2,l.1-r.1)

theorem directions (cost : ∀ x, SmallRat2 n (real2 (M x)))
    (face : A.ConvexRows (real2 ∘ M)) (axis : A.DistinctX (real2 ∘ M)) :
    A.Supports (real2 ∘ M) (vector A (real2 ∘ M)) (bound n) := by
  let Y := real2 ∘ M
  refine ⟨bound_large n,?_,?_,fun x y => slope_bound (cost x) (cost y),?_⟩
  · intro p
    have same : A.owner (A.along.symm p) = A.owner (A.along p) := by
      rw [← A.stays (A.along.symm p),Equiv.apply_symm_apply,A.stays]
    have ne : A.along.symm p ≠ A.along p := fun e =>
      A.long p ((congrArg A.along e.symm).trans (A.along.apply_symm_apply p))
    exact sub_ne_zero.mpr (axis _ _ same ne)
  · intro x
    change |(-((Y (A.along x)).2-(Y (A.along.symm x)).2) /
      ((Y (A.along.symm x)).1-(Y (A.along x)).1))| < _
    rw [neg_sub]
    exact slope_bound (cost (A.along.symm x)) (cost (A.along x))
  intro p x own xp
  let l := A.along.symm p
  let r := A.along p
  have el : A.along l = p := A.along.apply_symm_apply _
  have al : A.owner l = A.owner p := by rw [← A.stays l,el]
  have lr : l ≠ r := fun e => A.long p ((congrArg A.along e.symm).trans el)
  have eq : dot2 (vector A Y p) (Y x-Y p) =
      -(Cell.turn (Y l) (Y p) (Y x)) - Cell.turn (Y p) (Y r) (Y x) := by
    simp only [vector,l,r,dot2,Cell.turn,Plane.det,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [eq]
  have hl (z : x ≠ l) : 0 < Cell.turn (Y l) (Y p) (Y x) := by
    simpa only [el] using face l x (al.trans own.symm) z (by rw [el]; exact xp)
  have hr (z : x ≠ r) : 0 < Cell.turn (Y p) (Y r) (Y x) := face p x own.symm xp z
  by_cases m : x = l
  · subst x
    have z : Cell.turn (Y l) (Y p) (Y l) = 0 := by simp [Cell.turn,Plane.det]
    linarith only [z,hr lr]
  by_cases k : x = r
  · subst x
    have z : Cell.turn (Y p) (Y r) (Y r) = 0 := by simp [Cell.turn,Plane.det,mul_comm]
    linarith only [z,hl m]
  linarith only [hl m,hr k]

theorem positive (A : Pins U K R) (M : R → P2) (x : R) :
    0 < (vector A (real2 ∘ M) x).2 ↔ (M (A.along x)).1 < (M (A.along.symm x)).1 := by
  simp [vector,real2,sub_pos]

end VertexDecision.Universal.Shear
