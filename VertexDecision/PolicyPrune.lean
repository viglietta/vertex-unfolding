import VertexDecision.PolicyPrograms

namespace VertexDecision.PolicyPrint.Compact
open ETR

variable {A : Type} {n b : ℕ}

def gate (both : Bool) (p q : Formula A) : Formula A :=
  if both then p.and q else p.or q

def combine (both : Bool) (p q : Formula A) : Formula A :=
  match p,q with
  | .const u,r => if u = both then r else .const u
  | r,.const u => if u = both then r else .const u
  | r,s => gate both r s

def prune : Formula A → Formula A
  | .and p q => combine true (prune p) (prune q)
  | .or p q => combine false (prune p) (prune q)
  | x => x

theorem combine_eval (w : A → ℝ) (both : Bool) (p q : Formula A) :
    (combine both p q).eval w ↔ (gate both p q).eval w := by
  unfold combine
  split
  · rename_i _ u
    cases both <;> cases u <;> simp [gate,Formula.eval]
  · rename_i _ u _
    cases both <;> cases u <;> simp [gate,Formula.eval]
  rfl

theorem prune_eval (w : A → ℝ) (p : Formula A) : (prune p).eval w ↔ p.eval w := by
  induction p with
  | and a b x y | or a b x y => simp only [prune,combine_eval,gate,ite_true,ite_false,
      Bool.false_eq_true,Formula.eval,x,y]
  | _ => rfl

theorem combine_size (both : Bool) (p q : Formula A) :
    (combine both p q).size ≤ p.size + q.size + 1 := by
  unfold combine
  split
  · split <;> simp only [Formula.size] <;> omega
  · split <;> simp only [Formula.size] <;> omega
  unfold gate
  split <;> exact le_rfl

theorem prune_size (p : Formula A) : (prune p).size ≤ p.size := by
  induction p with
  | and a b h k | or a b h k =>
    exact (combine_size _ _ _).trans (Nat.add_le_add_right (Nat.add_le_add h k) 1)
  | _ => exact le_rfl

theorem combine_quad (both : Bool) {p q : Formula A} (hp : p.quadratic b) (hq : q.quadratic b) :
    (combine both p q).quadratic b := by
  unfold combine
  split
  · split
    · exact hq
    exact trivial
  · split
    · exact hp
    exact trivial
  unfold gate
  split <;> exact ⟨hp,hq⟩

theorem prune_quad {p : Formula A} (h : p.quadratic b) : (prune p).quadratic b := by
  induction p with
  | and a b x y | or a b x y => exact combine_quad _ (x h.1) (y h.2)
  | _ => exact h

theorem combine_length (both : Bool) (p q : Formula (Fin n)) :
    (Binary.body (combine both p q)).length ≤ (Binary.body p).length + (Binary.body q).length +
      (if both then 3 else 2) := by
  unfold combine
  split
  · split <;> simp only [Binary.body,List.length_cons,List.length_nil] <;> omega
  · split <;> simp only [Binary.body,List.length_cons,List.length_nil] <;> omega
  cases both <;> simp [gate,Binary.body]

theorem prune_length (p : Formula (Fin n)) :
    (Binary.body (prune p)).length ≤ (Binary.body p).length := by
  induction p with
  | and a b x y =>
    apply (combine_length true _ _).trans
    simp only [Binary.body,List.length_cons,List.length_append,ite_true]
    omega
  | or a b x y =>
    apply (combine_length false _ _).trans
    simp only [Binary.body,List.length_cons,List.length_append,Bool.false_eq_true,ite_false]
    omega
  | _ => exact le_rfl

end VertexDecision.PolicyPrint.Compact
