import Std
import Bloom.Foundations

namespace Bloom
universe u
variable {X : Type u}

inductive Count (R : X → X → Prop) (w : X → X → Nat) : X → X → Nat → Prop where
  | stay (x : X) : Count R w x x 0
  | step {x y z : X} {n : Nat} : R x y → Count R w y z n → Count R w x z (w x y + n)

variable {R : X → X → Prop} {w : X → X → Nat} {x y z : X} {n m : Nat}

theorem Count.trans (p : Count R w x y n) (q : Count R w y z m) : Count R w x z (n+m) := by
  induction p with
  | stay => rwa [Nat.zero_add]
  | step e _ ih => rw [Nat.add_assoc]; exact .step e (ih q)

theorem Count.single (e : R x y) : Count R w x y (w x y) := .step e (.stay _)

theorem Count.walk (p : Count R w x y n) : Walk R x y := by
  induction p with
  | stay => exact .stay _
  | step e _ ih => exact .step e ih

theorem Walk.count (p : Walk R x y) (w : X → X → Nat) : ∃ n, Count R w x y n := by
  induction p with
  | stay => exact ⟨_,.stay _⟩
  | step e _ ih =>
    obtain ⟨_,q⟩ := ih
    exact ⟨_,.step e q⟩

theorem Count.lift {S : X → X → Prop} (sub : ∀ {a b}, R a b → S a b)
    (p : Count R w x y n) : Count S w x y n := by
  induction p with
  | stay => exact .stay _
  | step e _ ih => exact .step (sub e) ih

end Bloom
