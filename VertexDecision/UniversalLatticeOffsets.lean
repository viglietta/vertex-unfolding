import VertexDecision.UniversalLatticeBase

namespace VertexDecision.Universal.Lattice
open Flare Trace

variable {u a b : ℤ} {r s : ℝ} {p q : XY} {x y : V2}

def fortieths (u a : ℤ) := 500000000000000000*a*u^4
def half (u : ℤ) := fortieths u 20
def tenth (u : ℤ) := fortieths u 4
def twentieth (u : ℤ) := fortieths u 2
def two (u : ℤ) := whole u 2
def eight (u : ℤ) := whole u 8
def arm (u : ℤ) := fortieths u 115
def halfRate (u : ℤ) := 10000000000000000000*u^3
def square (u : ℤ) := 20000000000000000000*u^2
def fourth (_u : ℤ) : ℤ := 20000000000000000000
def reach (u : ℤ) := arm u - square u

def rise (u : ℤ) : Build.Test → ℤ
  | .zero | .slant => 0
  | .low => 10000000000000000000
  | .high => -(2*fourth u)
  | .lower => fourth u
  | .upper => -fourth u

def skew (t : Build.Test) : ℤ := if t = .slant then 1 else 0

theorem fortieths_ok (u a : ℤ) : LR u (fortieths u a) ((a:ℝ)/40) := by
  simp [LR,fortieths,unit_eq]
  ring

theorem half_ok (u : ℤ) : LR u (half u) (1/2) := by
  unfold half
  convert fortieths_ok u 20 using 1
  norm_num

theorem tenth_ok (u : ℤ) : LR u (tenth u) (1/10) := by
  unfold tenth
  convert fortieths_ok u 4 using 1
  norm_num

theorem twentieth_ok (u : ℤ) : LR u (twentieth u) (1/20) := by
  unfold twentieth
  convert fortieths_ok u 2 using 1
  norm_num

theorem two_ok (u : ℤ) : LR u (two u) 2 := by simpa [two] using whole_ok u 2
theorem eight_ok (u : ℤ) : LR u (eight u) 8 := by simpa [eight] using whole_ok u 8

theorem arm_ok (u : ℤ) : LR u (arm u) (23/8) := by
  unfold arm
  convert fortieths_ok u 115 using 1
  norm_num

theorem halfRate_ok (hu : 0 < u) : LR u (halfRate u) (rate u/2) := by
  have p : 0 < (u:ℝ) := by exact_mod_cast hu
  simp [LR,halfRate,rate,unit_eq]
  field_simp
  ring

theorem square_ok (hu : 0 < u) : LR u (square u) (rate u^2) := by
  have p : 0 < (u:ℝ) := by exact_mod_cast hu
  simp [LR,square,rate,unit_eq]
  field_simp

theorem fourth_ok (hu : 0 < u) : LR u (fourth u) (rate u^4) := by
  have p : 0 < (u:ℝ) := by exact_mod_cast hu
  simp [LR,fourth,rate,unit_eq]
  field_simp

theorem reach_ok (hu : 0 < u) : LR u (reach u) (23/8-rate u^2) :=
  (arm_ok u).sub (square_ok hu)

theorem rise_ok (hu : 0 < u) (t : Build.Test) : LR u (rise u t) (t.rise (rate u^4)) := by
  have p := (fourth_ok hu).real
  norm_num [fourth] at p
  cases t <;> simp [LR,rise,Build.Test.rise,fourth] <;> linarith

theorem skew_ok (t : Build.Test) : (skew t : ℝ) = t.skew := by
  cases t <;> simp [skew,Build.Test.skew]

theorem rise_shift (u : ℤ) (long : Bool) :
    Bar.shift (u^4) (if long then 10000000 else 0) = if long then rate u^4 else 0 := by
  cases long <;> simp [Bar.shift,rate]
  ring

theorem shift_ok (hu : 0 < u) (t : Build.Test) :
    LR u (arm u + rise u t) (23/8 + t.rise (rate u^4)) := (arm_ok u).add (rise_ok hu t)

end VertexDecision.Universal.Lattice

