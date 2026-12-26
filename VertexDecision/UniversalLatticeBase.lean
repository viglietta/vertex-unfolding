import VertexDecision.UniversalBarRod
import VertexDecision.UniversalGuide
import VertexDecision.Tap
import VertexDecision.Stations

namespace VertexDecision.Universal.Lattice
open Flare Trace

variable {u a b : ℤ} {r s : ℝ} {p q : XY} {x y : V2}

noncomputable def rate (u : ℤ) : ℝ := 1/(u:ℝ)
noncomputable def unit (u : ℤ) := Bar.units (Bar.scale (u^4))
def factor (u : ℤ) : ℤ := 10000000 * Bar.scale (u^4)

def LR (u a : ℤ) (r : ℝ) : Prop := (a:ℝ) = unit u * r
def At (u : ℤ) (p : XY) (x : V2) : Prop := realPt p = unit u • x

theorem factor_eq (u : ℤ) : (factor u : ℝ) = unit u := by
  simp [factor,unit,Bar.units]

theorem unit_eq (u : ℤ) : unit u = 20000000000000000000 * (u:ℝ)^4 := by
  simp [unit,Bar.units,Bar.scale]
  ring

theorem positive (h : 10^9 ≤ u) : 0 < u :=
  lt_of_lt_of_le (by decide) h

theorem unit_pos (h : 0 < u) : 0 < unit u := by
  rw [unit_eq]
  positivity

theorem tiny (h : 10^9 ≤ u) : Tiny (rate u) := by
  have p : 0 < (u:ℝ) := by exact_mod_cast positive h
  refine ⟨one_div_pos.mpr p,one_div_le_one_div_of_le (by norm_num) ?_⟩
  exact_mod_cast (show (1000000000:ℤ) ≤ u by norm_num at h; exact h)

theorem LR.real (h : LR u a r) : (a:ℝ) = unit u * r := h

theorem LR.zero (u : ℤ) : LR u 0 0 := by simp [LR]

theorem LR.add (h : LR u a r) (k : LR u b s) : LR u (a+b) (r+s) := by
  rw [LR,Int.cast_add,h.real,k.real,mul_add]

theorem LR.sub (h : LR u a r) (k : LR u b s) : LR u (a-b) (r-s) := by
  rw [LR,Int.cast_sub,h.real,k.real,mul_sub]

theorem LR.neg (h : LR u a r) : LR u (-a) (-r) := by
  rw [LR,Int.cast_neg,h.real,mul_neg]

theorem LR.times (h : LR u a r) (n : ℤ) : LR u (n*a) (n*r) := by
  rw [LR,Int.cast_mul,h.real]
  ring

theorem LR.xy (h : LR u a r) (k : LR u b s) : At u (a,b) (r,s) :=
  Prod.ext h.real k.real

theorem At.real (h : At u p x) : realPt p = unit u • x := h

theorem At.zero (u : ℤ) : At u 0 0 := by ext <;> simp [realPt]

theorem At.add (h : At u p x) (k : At u q y) : At u (p+q) (x+y) := by
  rw [At,smul_add,← h.real,← k.real]
  ext <;> simp [realPt]

theorem At.sub (h : At u p x) (k : At u q y) : At u (p-q) (x-y) := by
  rw [At,smul_sub,← h.real,← k.real]
  ext <;> simp [realPt]

theorem At.neg (h : At u p x) : At u (-p) (-x) := by
  rw [At,smul_neg,← h.real]
  ext <;> simp [realPt]

def along (a : ℤ) (v : XY) : XY := (a*v.1,a*v.2)

theorem LR.along (h : LR u a r) (v : XY) : At u (Lattice.along a v) (r • realPt v) := by
  rw [At]
  ext <;> simp [Lattice.along,realPt,h.real,mul_assoc]

def whole (u a : ℤ) : ℤ := factor u * a

theorem whole_ok (u a : ℤ) : LR u (whole u a) a := by
  simp [LR,whole,factor_eq]

def grid (u : ℤ) (p : XY) := along (factor u) p

theorem grid_ok (u : ℤ) (p : XY) : At u (grid u p) (realPt p) := by
  rw [At]
  ext <;> simp [realPt,grid,along,factor_eq]

variable {F : Type} {D : Board F} {i j : F}

theorem At.mark (h : At u p x) (w : p ∈ D.corners i) : D.mark (unit u) i x :=
  ⟨p,w,h⟩

theorem At.pin (h : At u p x) (k : At u q y) (w : (⟨i,j,p,q⟩ : Pin F) ∈ D.pins) :
    D.pinAt (unit u) i j x y := ⟨p,q,w,h,k⟩

end VertexDecision.Universal.Lattice

