import Mathlib.Data.Fintype.Pi
import VertexDecision.Quadratic

namespace VertexDecision.RealSystem

variable {R C : Type} [Fintype R] [Fintype C]

def height (n B : ℕ) : ℕ := 2*n*B+2

theorem short_kernel (A : C → R → ℤ) (B : ℕ)
    (small : ∀ j i, |A j i| ≤ B) (size : 2*Fintype.card R < Fintype.card C) :
    ∃ c : C → ℤ, (∃ j, c j ≠ 0) ∧ (∀ j, |c j| ≤ (height (Fintype.card C) B:ℤ)) ∧
      ∀ i, ∑ j, c j*A j i = 0 := by
  classical
  let n := Fintype.card C
  let H := height n B
  have hp : 1 < H := by unfold H height; omega
  let val (x : C → Fin H) (i : R) := ∑ j, (x j).val * A j i
  let z : ℤ := (n:ℤ)*H*B
  have total : 2*z < (H:ℤ)^2 := by
    have hk : (H:ℤ) = 2*n*B+2 := by unfold H height; push_cast; rfl
    have p : 1 < (H:ℤ) := by exact_mod_cast hp
    unfold z
    nlinarith [congrArg (fun k : ℤ => k*H) hk]
  have bound (x : C → Fin H) (i : R) : |val x i| ≤ z := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : C, (H:ℤ)*B := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul,Int.abs_natCast]
        exact mul_le_mul (by exact_mod_cast (x j).isLt.le) (small _ _) (by positivity) (by positivity)
      _ = z := by simp [n,z,mul_assoc]
  have ok (x : C → Fin H) (i : R) : 0 ≤ val x i+z ∧ (val x i+z).toNat < H^2 := by
    obtain ⟨a,b⟩ := abs_le.mp (bound x i)
    have q : (val x i+z) < ((H^2:ℕ):ℤ) := by push_cast; omega
    omega
  let out (x : C → Fin H) (i : R) : Fin (H^2) := ⟨(val x i+z).toNat,(ok x i).2⟩
  have bad : ¬ Function.Injective out := by
    intro inj
    have m := Fintype.card_le_of_injective out inj
    simp only [Fintype.card_fun,Fintype.card_fin,← pow_mul] at m
    exact (Nat.pow_lt_pow_right hp size).not_ge m
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x,y,eq,ne⟩ := bad
  refine ⟨fun j => ((x j).val:ℤ)-(y j).val,?_,?_,?_⟩
  · by_contra! all
    apply ne
    funext j
    exact Fin.ext (by have := all j; omega)
  · intro j
    change |((x j).val:ℤ)-(y j).val| ≤ (H:ℤ)
    rw [abs_le]
    have := (x j).isLt
    have := (y j).isLt
    omega
  · intro i
    have e : (val x i+z).toNat = (val y i+z).toNat := congrArg Fin.val (congrFun eq i)
    have w := (ok x i).1
    have k := (ok y i).1
    simp only [sub_mul,Finset.sum_sub_distrib]
    change val x i - val y i = 0
    omega

end VertexDecision.RealSystem
