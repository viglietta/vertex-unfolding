import VertexDecision.Formula

namespace VertexDecision.ETR
variable {A B F V : Type}

def Term.size : Term A → ℕ
  | .var _ | .int _ => 1
  | .sub a b | .add a b | .mul a b => a.size + b.size + 1

def Formula.size : Formula A → ℕ
  | .const _ => 1
  | .lt a b | .eq a b | .le a b => a.size + b.size + 1
  | .and a b | .or a b => a.size + b.size + 1

theorem size_all (xs : List B) (f : B → Formula A) (m : ℕ)
    (bound : ∀ x, (f x).size ≤ m) :
    (allOf xs f).size ≤ (m+1)*xs.length + 1 := by
  unfold allOf
  induction xs with
  | nil => simp [Formula.size]
  | cons x xs ih =>
    rw [List.foldr_cons, Formula.size, List.length_cons, Nat.mul_add, Nat.mul_one]
    have := bound x
    omega

theorem size_some (xs : List B) (f : B → Formula A) (m : ℕ)
    (bound : ∀ x, (f x).size ≤ m) :
    (someOf xs f).size ≤ (m+1)*xs.length + 1 := by
  unfold someOf
  induction xs with
  | nil => simp [Formula.size]
  | cons x xs ih =>
    rw [List.foldr_cons, Formula.size, List.length_cons, Nat.mul_add, Nat.mul_one]
    have := bound x
    omega

theorem size_lines (a b : List V) (f h : F) :
    (lines a b f h).size ≤ 20*(a.length+b.length)+18 := by
  let eqn (w : F) := fun i : V => Formula.eq (dot (nrm f h) (xy w i)) (offset f h)
  have p := size_all a (eqn f) 9 (fun _ => le_rfl)
  have q := size_all b (eqn h) 9 (fun _ => le_rfl)
  have r := size_all a (fun i => Formula.le (dot (nrm f h) (xy f i)) (offset f h)) 9
    (fun _ => le_rfl)
  have t := size_all b (fun i => Formula.le (offset f h) (dot (nrm f h) (xy h i))) 9
    (fun _ => le_rfl)
  have k : (Formula.lt (.int 0) (dot (nrm f h) (nrm f h) : Expr F V)).size = 9 := rfl
  simp only [lines,Formula.size,eqn] at *
  omega

theorem size_parent (is : List V) (h f : F) : (parent is h f).size ≤ 8*is.length+5 := by
  have p := size_some is (fun i =>
      Formula.and (.eq (xy f i).1 (xy h i).1) (.eq (xy f i).2 (xy h i).2)) 7
      (fun _ => le_rfl)
  simp only [parent, Formula.size, rnk,Term.size]
  omega

variable [DecidableEq F] [DecidableEq V]

def budget (faces vertices : ℕ) :=
  (18*vertices*vertices + 2*vertices + (48*vertices+25)*faces + 9)*faces + 1

theorem size_compile (fs : List F) (vs : F → List V) (pos : V → Point) (root : F)
    (m : ℕ) (bound : ∀ f, (vs f).length ≤ m) :
    (compile fs vs pos root).size ≤ budget fs.length m := by
  let n := fs.length
  let b := 18*m*m + 2*m + (48*m+25)*n + 8
  unfold compile
  apply size_all _ _ b
  intro f
  have first := size_all (vs f) (fun i => allOf (vs f) (fun j => rigid pos f i j))
    (18*m+1) (by
      intro i
      have q := size_all (vs f) (fun j => rigid pos f i j) 17 (fun _ => le_rfl)
      exact q.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 18 (bound f)) 1))
  have first' := first.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (bound f)) 1)
  have second := size_all fs (fun h => if f = h then Formula.const true
      else lines (vs f) (vs h) f h) (40*m+18) (by
        intro h
        split
        · simp [Formula.size]
        · have u := size_lines (vs f) (vs h) f h
          have := bound f
          have := bound h
          omega)
  have third := size_some fs (fun h =>
     parent ((vs f).filter (fun i => decide (i ∈ vs h))) h f) (8*m+5) (by
        intro h
        exact (size_parent _ _ _).trans (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ ((List.length_filter_le _ _).trans (bound f))) 5))
  simp only [Formula.size,b,n]
  simp only [Nat.add_mul,Nat.mul_assoc] at first' second third ⊢
  omega

theorem distance_bits (p q : Point) (l : ℕ)
    (b : ∀ x ∈ [p.1,p.2.1,p.2.2,q.1,q.2.1,q.2.2], |x| ≤ (2:ℤ)^l) :
    0 ≤ distSq p q ∧ distSq p q < 2^(2*l+4) := by
  let m := (2:ℤ)^l
  have pos : 0 < m := by unfold m; positivity
  have d (x y : ℤ) (hx : |x| ≤ m) (hy : |y| ≤ m) : (x-y)^2 ≤ (2*m)^2 := by
    obtain ⟨u,v⟩ := abs_le.mp hx
    obtain ⟨w,z⟩ := abs_le.mp hy
    exact sq_le_sq' (by linarith) (by linarith)
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at b
  obtain ⟨a,c,e,f,g,h⟩ := b
  rw [Nat.mul_comm 2 l,pow_add,pow_mul]
  change 0 ≤ distSq p q ∧ distSq p q < m^2*2^4
  unfold distSq
  constructor
  · positivity
  · nlinarith [d _ _ a f,d _ _ c g,d _ _ e h]

end VertexDecision.ETR
