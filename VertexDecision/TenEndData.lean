import VertexDecision.TenEndCycle

noncomputable section
namespace VertexDecision.Ten.End
open Flare

def comparison : Fin 10 → Index 6
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (2,0)
  | 3 => (3,0)
  | 4 => (3,2)
  | 5 => (3,4)
  | 6 => (4,0)
  | 7 => (5,0)
  | 8 => (5,2)
  | 9 => (5,4)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem comparison_laws : Laws comparison := by decide

def pointed : Fin 9 → Index 7
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (2,0)
  | 3 => (3,0)
  | 4 => (3,3)
  | 5 => (4,0)
  | 6 => (5,0)
  | 7 => (6,0)
  | 8 => (6,3)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem pointed_laws : Laws pointed := by decide

def lowerR : Fin 10 → Index 7
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (2,0)
  | 3 => (3,0)
  | 4 => (3,3)
  | 5 => (4,0)
  | 6 => (4,5)
  | 7 => (5,0)
  | 8 => (6,0)
  | 9 => (6,3)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem lowerR_laws : Laws lowerR := by decide

def lowerL : Fin 10 → Index 7
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (2,0)
  | 3 => (3,0)
  | 4 => (3,3)
  | 5 => (4,0)
  | 6 => (5,0)
  | 7 => (5,1)
  | 8 => (6,0)
  | 9 => (6,3)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem lowerL_laws : Laws lowerL := by decide

def pendant : Fin 9 → Index 3
  | 0 => (0,0)
  | 1 => (0,1)
  | 2 => (0,3)
  | 3 => (1,0)
  | 4 => (1,2)
  | 5 => (1,4)
  | 6 => (2,0)
  | 7 => (2,3)
  | 8 => (2,5)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem pendant_laws : Laws pendant := by decide

def flat (d y z : ℝ) : Fin 6 → V2
  | 0 => (-3/4,237/400*d)
  | 1 => (-3/20,33/400*d)
  | 2 => (0,0)
  | 3 => (3/4,33/80*d)
  | 4 => (1/10,y)
  | 5 => (-1/10,z)

def front (d : ℝ) (a b c : V2) : Fin 7 → V2
  | 0 => (-3/4,237/400*d)
  | 1 => (-3/20,33/400*d)
  | 2 => (0,0)
  | 3 => (3/4,33/80*d)
  | 4 => a
  | 5 => b
  | 6 => c

def triangle : Fin 3 → V2
  | 0 => (0,0)
  | 1 => (4/25,3/25)
  | 2 => (-3/25,4/25)

def jawR (d x y : ℝ) := front d (2,15/8) (0,23/8) (-x,y)

def jawL (d x y : ℝ) := front d (x,y) (0,23/8) (-2,15/8)

def tether (d δ : ℝ) :=
  front d (1/2,23/8-δ-δ/20) (0,23/8-δ) (-1/2,23/8-δ-δ/20)

def τ (δ : ℝ) := δ/1000

def H (d δ : ℝ) := (τ δ)^2*d

structure Range (d δ : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1/10000
  low : 0 < δ
  top : δ ≤ 1/1000

variable {d δ : ℝ}

theorem params {L σ : ℝ} (big : 10000 ≤ L) (lo : 0 < σ) (hi : σ ≤ 1/100) :
    Range (1/L) (σ^2) := by
  have p : 0 < L := by linarith
  exact ⟨by positivity,(div_le_iff₀ p).mpr (by linarith),by positivity,by nlinarith⟩

theorem Range.positive (a : Range d δ) : 0 < τ δ := div_pos a.low (by norm_num)
theorem Range.tiny (a : Range d δ) : τ δ ≤ 1/1000000 := by unfold τ; linarith only [a.top]
theorem Range.frac_bound (a : Range d δ) : τ δ ≤ 1/100 := by linarith only [a.tiny]

theorem Range.bend_pos (a : Range d δ) : 0 < H d δ :=
  mul_pos (pow_pos a.positive _) a.pos

theorem Range.bend_d (a : Range d δ) : H d δ ≤ d/1000000000000 := by
  unfold H
  have b : (τ δ)^2 ≤ 1/1000000000000 := by nlinarith only [a.tiny,a.positive]
  linarith only [mul_le_mul_of_nonneg_right b a.pos.le]

theorem Range.bend_δ (a : Range d δ) : H d δ ≤ δ/1000000000000 := by
  unfold H
  have z := mul_le_mul_of_nonneg_right a.small (sq_nonneg (τ δ))
  have y := mul_le_mul_of_nonneg_right a.tiny a.positive.le
  unfold τ at *
  linarith only [z,y,a.low]

theorem Range.bend_hi (a : Range d δ) : H d δ ≤ 1/10000000000000000 := by
  linarith only [a.bend_d,a.small]

theorem Range.unit (a : Range d δ) : H d δ ≤ 1 := by linarith only [a.bend_hi]

end VertexDecision.Ten.End
