module

public import ConvexUnfolding.Util.Radix

/-!
# Finite natural-number sums and positional linearity

These elementary lemmas use finite lists only. They provide the distributivity
needed to compile the SAT digit columns to ordinary positive integer row weights.
-/

@[expose] public section

namespace ConvexUnfolding.FiniteSum

open ConvexUnfolding.Radix

/-- The sum of `f x` over all entries of the finite list, counting repeated entries. -/
def total {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + total xs f

theorem total_congr {α : Type} (xs : List α) {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [total]
      rw [h x (by simp), ih (by intro y hy; exact h y (by simp [hy]))]

theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih, Nat.add_assoc, Nat.add_left_comm]

theorem total_mul {α : Type} (xs : List α) (k : Nat) (f : α → Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.mul_add]

theorem total_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
      induction ys with
      | nil => rfl
      | cons y ys ih => simpa [total] using ih
  | cons x xs ih =>
      simp only [total]
      rw [total_add, ih]

theorem total_zero {α : Type} (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

theorem total_indicator_absent {α : Type} [DecidableEq α]
    (xs : List α) (a : α) (k : Nat) (h : a ∉ xs) :
    total xs (fun x => if x = a then k else 0) = 0 := by
  apply Eq.trans (total_congr xs (fun x hx => ?_)) (total_zero xs)
  have hxa : x ≠ a := by intro he; subst x; exact h hx
  simp [hxa]

theorem total_indicator {α : Type} [DecidableEq α]
    (xs : List α) (a : α) (k : Nat) (hnd : xs.Nodup) (ha : a ∈ xs) :
    total xs (fun x => if x = a then k else 0) = k := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
      have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
      have ht : xs.Nodup := (List.nodup_cons.mp hnd).2
      rcases List.mem_cons.mp ha with he | hm
      · subst a
        simp [total, total_indicator_absent xs x k hx]
      · have hxa : x ≠ a := by intro he; subst a; exact hx hm
        simp [total, hxa, ih ht hm]

theorem value_append (base : Nat) (xs ys : List Nat) :
    value base (xs ++ ys) = value base xs + base ^ xs.length * value base ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
      simp [value, ih, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc,
        Nat.mul_comm, Nat.add_assoc]

theorem value_map_add {α : Type} (base : Nat) (xs : List α) (f g : α → Nat) :
    value base (xs.map (fun x => f x + g x)) =
      value base (xs.map f) + value base (xs.map g) := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
      simp [value, ih, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm]

theorem value_map_mul {α : Type} (base : Nat) (xs : List α) (k : Nat) (f : α → Nat) :
    value base (xs.map (fun x => k * f x)) = k * value base (xs.map f) := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
      simp [value, ih, Nat.mul_add, Nat.mul_left_comm]

theorem value_map_total {α β : Type} (base : Nat) (xs : List α)
    (ys : List β) (f : β → α → Nat) :
    value base (xs.map (fun x => total ys (fun y => f y x))) =
      total ys (fun y => value base (xs.map (f y))) := by
  induction ys with
  | nil =>
      induction xs with
      | nil => rfl
      | cons x xs ih => simpa [value, total] using congrArg (fun n => base * n) ih
  | cons y ys ih => simp [total, value_map_add, ih]

end ConvexUnfolding.FiniteSum
