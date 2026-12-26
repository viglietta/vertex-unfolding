module

public import Init

/-!
# Carry-free positional encodings

The value of a digit list is read least significant digit first. Equal-length
lists with digits strictly below the radix have equal values exactly when
their digits agree. These lemmas are the arithmetic part of both the former
base-four exact-one encoding and the simpler base-eight SAT encoding.
-/

@[expose] public section

namespace ConvexUnfolding.Radix

/-- Positional value, with the least significant digit first. -/
def value (base : Nat) : List Nat → Nat
  | [] => 0
  | digit :: rest => digit + base * value base rest

/-- Every digit lies in the usual range for the chosen base. -/
def Bounded (base : Nat) (digits : List Nat) : Prop :=
  ∀ digit, digit ∈ digits → digit < base

theorem digit_tail_unique {base a b x y : Nat}
    (ha : a < base) (hb : b < base)
    (h : a + base * x = b + base * y) : a = b ∧ x = y := by
  have hxy : x ≤ y := by
    by_cases hn : x ≤ y
    · exact hn
    · have hstep : y + 1 ≤ x := by omega
      have hm := Nat.mul_le_mul_left base hstep
      simp only [Nat.mul_add, Nat.mul_one] at hm
      omega
  have hyx : y ≤ x := by
    by_cases hn : y ≤ x
    · exact hn
    · have hstep : x + 1 ≤ y := by omega
      have hm := Nat.mul_le_mul_left base hstep
      simp only [Nat.mul_add, Nat.mul_one] at hm
      omega
  have heq : x = y := Nat.le_antisymm hxy hyx
  subst y
  exact ⟨by omega, rfl⟩

theorem value_injective_of_bounded {base : Nat} {xs ys : List Nat}
    (hlen : xs.length = ys.length)
    (hx : Bounded base xs) (hy : Bounded base ys)
    (hvalue : value base xs = value base ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          have hxx : x < base := hx x (by simp)
          have hyy : y < base := hy y (by simp)
          obtain ⟨hxy, htail⟩ := digit_tail_unique hxx hyy hvalue
          have hxt : Bounded base xs := by
            intro d hd
            exact hx d (by simp [hd])
          have hyt : Bounded base ys := by
            intro d hd
            exact hy d (by simp [hd])
          have htlen : xs.length = ys.length := by simpa using hlen
          rw [hxy, ih htlen hxt hyt htail]

theorem value_eq_iff {base : Nat} {xs ys : List Nat}
    (hlen : xs.length = ys.length)
    (hx : Bounded base xs) (hy : Bounded base ys) :
    value base xs = value base ys ↔ xs = ys := by
  constructor
  · exact value_injective_of_bounded hlen hx hy
  · intro h
    subst ys
    rfl

/-- A length-d digit string has value strictly below the d-th power. -/
theorem value_lt_pow {base : Nat} (_hbase : 0 < base)
    (digits : List Nat) (hdigits : Bounded base digits) :
    value base digits < base ^ digits.length := by
  induction digits with
  | nil => simp [value]
  | cons digit rest ih =>
      have hd : digit < base := hdigits digit (by simp)
      have hr : Bounded base rest := by
        intro d h
        exact hdigits d (by simp [h])
      have ht := ih hr
      have hstep : value base rest + 1 ≤ base ^ rest.length := by omega
      have hm := Nat.mul_le_mul_left base hstep
      simp only [Nat.mul_add, Nat.mul_one] at hm
      simp only [value, List.length_cons, Nat.pow_succ]
      rw [Nat.mul_comm (base ^ rest.length) base]
      omega

/-- The two optional slack digits 1 and 2 fill a target digit of 4 iff k>0. -/
theorem clause_slack_iff {k : Nat} (hk : k ≤ 3) :
    (∃ a b : Bool, k + a.toNat + 2 * b.toNat = 4) ↔ 0 < k := by
  constructor
  · rintro ⟨a, b, h⟩
    cases a <;> cases b <;> simp_all
  · intro h
    have hkcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hkcases with h1 | h2 | h3
    · exact ⟨true, true, by simp [h1]⟩
    · exact ⟨false, true, by simp [h2]⟩
    · exact ⟨true, false, by simp [h3]⟩

/-- Before the balancing weight is added, a clause column has at most 6. -/
theorem clause_column_below_eight {k : Nat} (hk : k ≤ 3) (a b : Bool) :
    k + a.toNat + 2 * b.toNat < 8 := by
  cases a <;> cases b <;> simp_all <;> omega

/-- The balancing atom is too large to occur in a target-sum selection. -/
theorem balancing_atom_excluded {T slack selected : Nat}
    (hslack : 0 < slack) (h : T + 2 * slack + selected = T) : False := by
  omega

/-- An additive form of W=2T-2S avoids truncated subtraction. -/
theorem balancing_total {T slack W : Nat} (h : W + 2 * slack = 2 * T) :
    W + (T + 2 * slack) = 3 * T := by
  omega

end ConvexUnfolding.Radix
