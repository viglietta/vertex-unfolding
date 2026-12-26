import VertexDecision.ExecutableOutline

namespace VertexDecision.Scan
open Cap Cap.Pins Cap.Plates

variable {U K R : Type} [DecidableEq U] [DecidableEq R]
  (A : Pins U K R) (es : List K)

def swapClock (x : R) : List K → R × ℕ
  | [] => (x,1)
  | i::is =>
    let l := A.pin (.inl i)
    let r := A.pin (.inr i)
    if l=x then (r,1) else if r=x then (l,2) else
      let q := swapClock x is
      (q.1,q.2+2)

omit [DecidableEq U] in
theorem swapClock_eq (x : R) : (swapClock A x es).1 = swap A es x := by
  induction es with
  | nil => rfl
  | cons i is ih =>
    rw [swapClock]
    unfold swap at ih ⊢
    simp only [List.find?_cons]
    by_cases l : A.pin (.inl i) = x
    · simp [l]
    by_cases r : A.pin (.inr i) = x
    · simp [l,r]
    simp [l,r,ih]

omit [DecidableEq U] in
theorem swapClock_le (x : R) : (swapClock A x es).2 ≤ 1+2*es.length := by
  induction es with
  | nil => exact le_rfl
  | cons i is ih =>
    rw [swapClock,List.length_cons]
    dsimp only
    split
    · omega
    split <;> dsimp only <;> omega

def walkClock (z : Token R) (x : R) : ℕ → R × ℕ
  | 0 => (x,1)
  | t+1 =>
    let y := swapClock A (A.along x) es
    let good := if gate z=0 then decide (A.owner x = A.owner z.1)
      else decide (A.along x = A.along z.1 ∨ y.1 = A.along z.1)
    if good then (x,y.2+5) else
      let p := walkClock z y.1 t
      (p.1,p.2+(y.2+5))

theorem walkClock_eq (z : Token R) (x : R) (t : ℕ) :
    (walkClock A es z x t).1 = firstHit (hop A es) (accepts A es z) x t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [walkClock,firstHit]
    simp only [accepts,swapClock_eq,hop]
    split <;> split <;> first | rfl | exact ih _

theorem walkClock_le (z : Token R) (x : R) (t : ℕ) :
    (walkClock A es z x t).2 ≤ 1+t*(2*es.length+6) := by
  induction t generalizing x with
  | zero => simp [walkClock]
  | succ t ih =>
    have l := swapClock_le A es (A.along x)
    have r := ih (swapClock A (A.along x) es).1
    rw [walkClock,Nat.succ_mul]
    dsimp only
    by_cases h : gate z = 0 <;> simp only [h, ↓reduceIte] <;> split <;> dsimp only <;> omega

variable [Fintype R]

def hubClock (z : Token R) : Token R × ℕ :=
  let q := walkClock A es z A.root (Fintype.card R)
  ((q.1,gate z),q.2+2)

def hubBudget (r k : ℕ) := 1+r*(2*k+6)+2

theorem hubClock_eq (z : Token R) : (hubClock A es z).1 = hub A es z :=
  Prod.ext (walkClock_eq _ _ _ _ _) rfl

theorem hubClock_le (z : Token R) :
    (hubClock A es z).2 ≤ hubBudget (Fintype.card R) es.length :=
  Nat.add_le_add_right (walkClock_le _ _ _ _ _) _

end VertexDecision.Scan
