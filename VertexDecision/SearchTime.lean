import VertexDecision.TreeSelect

namespace VertexDecision.Scan

variable {V C : Type} [DecidableEq V] (r : V)

def contains (v : V) : State V C → Bool × ℕ
  | [] => (decide (v = r),1)
  | e::l =>
    let a := contains v l
    (decide (e.dst = v) || a.1,a.2+1)

def first (l : State V C) : State V C → Option (Arc V C) × ℕ
  | [] => (none,0)
  | e::es =>
    let p := contains r e.src l
    let q := contains r e.dst l
    let f := first l es
    (if p.1 && !q.1 then some e else f.1,f.2+p.2+q.2)

def run (edges : State V C) : ℕ → State V C × ℕ
  | 0 => ([],0)
  | i+1 =>
    let h := run edges i
    let a := first r h.1 edges
    ((match a.1 with | none => h.1 | some e => e::h.1), h.2+a.2)

theorem contains_spec (v : V) (l : State V C) :
    contains r v l = (visited r l v,l.length+1) := by
  induction l with
  | nil => simp [contains,visited]
  | cons e l ih =>
    rw [contains,ih]
    simp [visited,Bool.or_left_comm]

theorem first_spec (l es : State V C) :
    first r l es = (es.find? (usable r l),es.length * (2*(l.length+1))) := by
  induction es with
  | nil => simp [first]
  | cons e es ih =>
    rw [first,ih,contains_spec,contains_spec]
    simp only [List.find?_cons,usable,List.length_cons,Nat.add_mul,one_mul]
    cases visited r l e.src && !visited r l e.dst <;> exact Prod.ext rfl (by dsimp; omega)

theorem depth_bound (es : State V C) (i : ℕ) : (search r es i).length ≤ i := by
  induction i with
  | zero => simp [search]
  | succ i ih =>
    rw [search]
    dsimp only
    split
    · exact Nat.le_succ_of_le ih
    · rw [List.length_cons]; omega

theorem run_spec (es : State V C) (i : ℕ) :
    (run r es i).1 = search r es i ∧ (run r es i).2 ≤ es.length * (2*i*i) := by
  induction i with
  | zero => simp [run,search]
  | succ i ih =>
    rw [run,search]
    dsimp only
    rw [ih.1,first_spec]
    refine ⟨rfl,?_⟩
    dsimp only
    have b := depth_bound r es i
    refine (Nat.add_le_add ih.2 (Nat.mul_le_mul_left es.length
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right b 1)))).trans ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by rw [Nat.mul_succ 2,Nat.mul_succ,Nat.add_mul]; omega)

end VertexDecision.Scan
