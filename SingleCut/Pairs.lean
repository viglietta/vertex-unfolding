import SingleCut.Lift
import SingleCut.Mass

namespace SingleCut.Column
open Seat

variable {ι J : Type} (h : Hardware ι J)

def W := (h.labels.map h.discount).sum
def Y := (h.items.map h.wt).sum

structure Budget (target : Nat) : Prop where
  balance : h.U + W h = h.labels.length * h.B + target
  room : W h + Y h < h.B

noncomputable def raw (P Q : ι × Bool → Prop) : Nat := by
  classical
  exact (h.labels.map fun l => (if P l then h.B else 0) +
    (if Q l then h.B - h.discount l else 0)).sum

private theorem total_le {A : Type} (xs : List A) (f : A → Nat) (n : Nat)
    (small : ∀ a, f a ≤ n) : (xs.map f).sum ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := small x
    omega

private theorem miss_cost {A : Type} (xs : List A) (f : A → Nat) (n : Nat)
    (small : ∀ a, f a ≤ n) (x : A) (hx : x ∈ xs) (zero : f x = 0) :
    (xs.map f).sum + n ≤ xs.length * n := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rcases List.mem_cons.mp hx with h | h
    · subst a
      have := total_le xs f n small
      omega
    · have := small a
      specialize ih h
      omega

variable {h} {t : Nat}

theorem Budget.occupied (budget : Budget h t) {P Q : ι × Bool → Prop} {j : Switches J}
    (excl : ∀ l, ¬(P l ∧ Q l)) (top : raw h P Q + extra h j = h.U) :
    ∀ l, P l ∨ Q l := by
  classical
  intro l
  apply Classical.byContradiction
  intro empty
  let f := fun u => (if P u then h.B else 0) + (if Q u then h.B - h.discount u else 0)
  have small : ∀ a, f a ≤ h.B := by
    intro a
    by_cases pa : P a
    · have nq : ¬ Q a := fun qa => excl a ⟨pa,qa⟩
      simp [f,pa,nq]
    · simp [f,pa]
      split <;> omega
  have miss : raw h P Q + h.B ≤ h.labels.length * h.B := by
    apply miss_cost h.labels f h.B small l (h.cover l)
    have np : ¬P l := fun hp => empty (.inl hp)
    have nq : ¬Q l := fun hq => empty (.inr hq)
    simp [f,np,nq]
  have a := budget.balance
  have b := budget.room
  have c : extra h j ≤ Y h := extra_le h j
  omega

private theorem sum_identity {A : Type} (xs : List A) (f g r : A → Nat) (b : Nat)
    (eq : ∀ a, f a + g a = b + r a) :
    (xs.map f).sum + (xs.map g).sum = xs.length * b + (xs.map r).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := eq a
    omega

theorem Budget.recover (budget : Budget h t) {P Q : ι × Bool → Prop} {j : Switches J}
    (excl : ∀ l, ¬(P l ∧ Q l)) (top : raw h P Q + extra h j = h.U) :
    mass h.labels h.discount P + extra h j = t := by
  classical
  have full := budget.occupied excl top
  have eq : raw h P Q + W h = h.labels.length * h.B + mass h.labels h.discount P := by
    unfold raw W mass
    apply sum_identity
    intro a
    rcases full a with p | q
    · have nq : ¬ Q a := fun z => excl a ⟨p,z⟩
      simp [p,nq]
    · have np : ¬ P a := fun z => excl a ⟨z,q⟩
      have := h.small a
      simp [np,q]
      omega
  have a := budget.balance
  omega

theorem Budget.pay (budget : Budget h t) {x : ι → Bool} {j : Switches J}
    (goal : mass h.labels h.discount (fun l => x l.1 = l.2) + extra h j = t) :
    base h (choose x) + extra h j = h.U := by
  classical
  have eq : base h (choose x) + W h =
      h.labels.length * h.B + mass h.labels h.discount (fun l => x l.1 = l.2) := by
    unfold base W mass
    apply sum_identity
    intro a
    by_cases p : x a.1 = a.2
    · simp [choose, p, cost]
    · have := h.small a
      simp [choose, p, cost]
      omega
  have a := budget.balance
  omega

end SingleCut.Column
