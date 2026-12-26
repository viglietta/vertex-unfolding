import VertexDecision.DyadicMarks
import VertexDecision.RateCost

namespace VertexDecision.Dyadic
open Cap.WallLine

def trials (m : ℕ) : ℕ := (m*4+1)*(m*4+1)+1
abbrev Row (m : ℕ) := Option (Fin m × Bool × Bool)

def slope {m : ℕ} : Row m → ℤ
  | none => 0
  | some (k,b,i) => code k.val b i

def trial {m : ℕ} (i : Fin (trials m)) (n : ℕ) : ℚ :=
  ((i.val:ℚ)+1) * tol (3*n+3*m+14)

variable {m : ℕ}

def affine (v : Row m → ℚ) (n : ℕ) (i : Fin (trials m)) (k : Row m) :=
  v k + (slope k:ℚ)*trial i n

def choose (v : Row m → ℚ) (n : ℕ) : Fin (trials m) :=
  let f i := decide (∀ j k, affine v n i j = affine v n i k → j=k)
  ((List.finRange (trials m)).find? f).getD ⟨0,Nat.succ_pos _⟩

theorem slope_inj : Function.Injective (slope (m:=m)) := by
  rintro (_|⟨k,b,i⟩) (_|⟨l,c,j⟩) h
  · rfl
  · exact (code_ne _ _ _ h.symm).elim
  · exact (code_ne _ _ _ h).elim
  obtain ⟨a,d,e⟩ := code_unique h
  rw [Fin.ext a,d,e]

theorem trial_inj (n : ℕ) : Function.Injective (fun i : Fin (trials m) => trial i n) := by
  intro i j e
  have p : 0 < tol (3*n+3*m+14) := by unfold tol;positivity
  exact Fin.ext (by exact_mod_cast add_right_cancel (mul_right_cancel₀ p.ne' e))

theorem exists_good (v : Row m → ℚ) (n : ℕ) :
    ∃ i, ∀ j k, affine v n i j = affine v n i k → j=k := by
  by_contra! h
  choose j k bad d using h
  have p : Function.Injective (fun i => (j i,k i)) := by
    intro i t e
    have u := congrArg Prod.fst e
    have w := congrArg Prod.snd e
    change j i = j t at u
    change k i = k t at w
    have l : (slope (j t):ℚ) - slope (k t) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast slope_inj.ne (d t))
    have x := bad i
    rw [u,w] at x
    have y := bad t
    unfold affine at x y
    apply trial_inj n
    apply mul_left_cancel₀ l
    linear_combination x - y
  have c := Fintype.card_le_of_injective _ p
  rw [Fintype.card_fin] at c
  simp [trials,Row] at c

theorem choose_good (v : Row m → ℚ) (n : ℕ) :
    Function.Injective (affine v n (choose v n)) := by
  let f (i : Fin (trials m)) := decide (∀ j k, affine v n i j = affine v n i k → j=k)
  have k : ∃ i, (List.finRange (trials m)).find? f = some i := by
    obtain ⟨i,hi⟩ := exists_good v n
    cases e : (List.finRange (trials m)).find? f with
    | some j => exact ⟨j,rfl⟩
    | none =>
      have t := List.find?_eq_none.mp e i (List.mem_finRange _)
      simp [f] at t
      obtain ⟨l,z,p,q⟩ := t
      exact (q (hi l z p)).elim
  obtain ⟨i,hi⟩ := k
  have e : choose v n = i := by
    change ((List.finRange (trials m)).find? f).getD _ = i
    rw [hi];rfl
  rw [e]
  have t := List.find?_some hi
  simp [f] at t
  exact fun _ _ => t _ _

end VertexDecision.Dyadic
