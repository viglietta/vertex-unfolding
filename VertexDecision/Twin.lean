import VertexDecision.RatCost

noncomputable section
namespace VertexDecision
open Flare
open scoped Classical

abbrev Seeds := ℝ → ℝ → Prop

inductive Twin (s : Seeds) : ℕ → ℝ → ℝ → Prop where
  | var {x y} : s x y → Twin s 1 x y
  | fixed {n x} : SmallRat n x → Twin s n x x
  | add {n m x y u v} : Twin s n x y → Twin s m u v → Twin s (n+m+1) (x+u) (y+v)
  | mul {n m x y u v} : Twin s n x y → Twin s m u v → Twin s (n+m) (x*u) (y*v)
  | inv {n x y} : Twin s n x y → Twin s n x⁻¹ y⁻¹
  | neg {n x y} : Twin s n x y → Twin s n (-x) (-y)
  | abs {n x y} : Twin s n x y → Twin s n |x| |y|
  | mono {n m x y} : Twin s n x y → n ≤ m → Twin s m x y

def Agrees (s : Seeds) (N : ℕ) :=
  ∀ ⦃n : ℕ⦄ ⦃x y : ℝ⦄, Twin s n x y → n ≤ N → (0 < x ↔ 0 < y)

def Twin2 (s : Seeds) (n : ℕ) (x y : V2) :=
  Twin s n x.1 y.1 ∧ Twin s n x.2 y.2
def Twin3 (s : Seeds) (n : ℕ) (x y : V3) :=
  Twin s n x.1 y.1 ∧ Twin2 s n x.2 y.2

variable {s : Seeds} {n m N : ℕ} {x y u v : ℝ}

theorem Agrees.mono (h : Agrees s N) (le : n ≤ N) : Agrees s n :=
  fun _ _ _ p e => h p (e.trans le)

namespace Twin

theorem zero (n : ℕ) : Twin s n 0 0 := fixed (SmallRat.zero _)
theorem one (n : ℕ) : Twin s n 1 1 := fixed (SmallRat.one _)
theorem two : Twin s 1 2 2 := fixed SmallRat.two
theorem sub (a : Twin s n x y) (b : Twin s m u v) : Twin s (n+m+1) (x-u) (y-v) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact a.add b.neg

theorem div (a : Twin s n x y) (b : Twin s m u v) : Twin s (n+m) (x/u) (y/v) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact a.mul b.inv

theorem pow (a : Twin s n x y) (k : ℕ) : Twin s (n*k) (x^k) (y^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact one _
  | succ k ih => rw [pow_succ,pow_succ,Nat.mul_succ]; exact ih.mul a

theorem sum {I : Type} {f g : I → ℝ} (t : Finset I)
    (a : ∀ i ∈ t, Twin s n (f i) (g i)) :
    Twin s ((n+1)*t.card) (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  induction t using Finset.induction_on with
  | empty => simp; exact zero _
  | @insert i t e ih =>
    rw [Finset.card_insert_of_notMem e,Finset.sum_insert e,Finset.sum_insert e]
    exact ((a i (Finset.mem_insert_self _ _)).add
      (ih (fun i t => a i (Finset.mem_insert_of_mem t)))).mono (by rw [Nat.mul_succ]; omega)

theorem pos (a : Twin s n x y) (h : Agrees s N) (e : n ≤ N) : 0 < x ↔ 0 < y := h a e

theorem lt (a : Twin s n x y) (b : Twin s m u v) (h : Agrees s N)
    (e : n+m+1 ≤ N) : x < u ↔ y < v := by
  simpa only [sub_pos] using h (b.sub a) (by omega)

theorem le (a : Twin s n x y) (b : Twin s m u v) (h : Agrees s N)
    (e : n+m+1 ≤ N) : x ≤ u ↔ y ≤ v := by
  simpa only [not_lt] using not_congr (b.lt a h (by omega))

theorem eq (a : Twin s n x y) (b : Twin s m u v) (h : Agrees s N)
    (e : n+m+1 ≤ N) : x = u ↔ y = v := by
  rw [le_antisymm_iff,le_antisymm_iff,a.le b h e,b.le a h (by omega)]

theorem ne (a : Twin s n x y) (b : Twin s m u v) (h : Agrees s N)
    (e : n+m+1 ≤ N) : x ≠ u ↔ y ≠ v := not_congr (a.eq b h e)

end Twin

theorem Twin2.mono {x y} (a : Twin2 s n x y) (e : n ≤ m) : Twin2 s m x y :=
  ⟨a.1.mono e,a.2.mono e⟩

theorem Twin3.mono {x y} (a : Twin3 s n x y) (e : n ≤ m) : Twin3 s m x y :=
  ⟨a.1.mono e,a.2.mono e⟩

end VertexDecision
