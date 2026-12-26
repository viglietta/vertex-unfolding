import Bloom.LongSize
import Bloom.LongSpectrum

namespace Bloom.Long

theorem variables (k : Nat) : Logic.N (test k) ≤ 1784*k + 2841 := by
  have h := (expr k).count 0 (Fin.succ 0)
  have g := expr_nodes k
  unfold Logic.N test
  omega

theorem weights (k : Nat) :
    Logic.K (test k) < 2^(3568*k+5680) ∧ (test k).T < 2^(3568*k+5680) ∧
    ∀ i, 0 < (test k).weight i ∧ (test k).weight i < 2^(3568*k+5680) := by
  obtain ⟨s,t,h⟩ := (expr k).bits 0 (Fin.succ 0)
  have g := expr_nodes k
  have le : 2 ^ (4*(2*(k+2)+5*(expr k).nodes+1)) ≤ 2^(3568*k+5680) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨Nat.lt_of_lt_of_le s le,Nat.lt_of_lt_of_le t le,
    fun i => ⟨(h i).1,Nat.lt_of_lt_of_le (h i).2 le⟩⟩

theorem loops (k n : Nat) : Steps (target k) (target k) n := by
  induction n with
  | zero => exact .stay _
  | succ n ih => exact ih.trans (Count.single (graph k).finish)

theorem lengths (k n : Nat) : Steps (source k) (target k) n ↔ 2^k+1 ≤ n := by
  constructor
  · intro p
    simpa using rank_le p
  · intro ge
    have p := (path k).trans (loops k (n-(2^k+1)))
    rwa [Nat.add_sub_of_le ge] at p

theorem spectrum (k n : Nat) :
    Logic.FeasibleCount (test k) n ↔ 2^k+1 ≤ n ∧ n % 2 = 1 := by
  rw [Logic.feasible_iff (graph k)]
  exact and_congr_left' (lengths k n)

theorem lower {k n : Nat} (p : Logic.FeasibleCount (test k) n) : 2^k+1 ≤ n :=
  ((spectrum k n).mp p).1

theorem exponential (k : Nat) (pos : 0 < k) :
    Logic.N (test k) = 1664*k+2391 ∧ Logic.FeasibleCount (test k) (2^k+1) ∧
      ∀ n, Logic.FeasibleCount (test k) n → 2^k+1 ≤ n := by
  refine ⟨variable_count k pos,(spectrum _ _).mpr ⟨Nat.le_refl _,?_⟩,fun _ => lower⟩
  cases k with
  | zero => contradiction
  | succ k => rw [Nat.pow_succ]; omega

theorem directions (k : Nat) :
    let t := test (k+1)
    ∃ b c, Logic.Entry t b ∧ Logic.Exit t c ∧
      Count (Logic.Edit t) Logic.toll b c (2^(k+1)+1) ∧
      Count (Logic.Edit t) Logic.upward b c (2^k+1) ∧
      Count (Logic.Edit t) Logic.downward b c (2^k) := by
  obtain ⟨b,c,h,p,q⟩ := (exponential (k+1) (by omega)).2.1
  have u := Logic.directional (graph _).bounds h p q
  rw [show (2^(k+1)+1)/2 = 2^k by rw [Nat.pow_succ]; omega] at u
  exact ⟨b,c,h,q,p,u⟩

end Bloom.Long
