import VertexDecision.PolicyCorrect

namespace VertexDecision.PolicyPrint
open Flare Variants ETR

abbrev merge := ContactOptions.Printer.join
abbrev times := ContactOptions.Printer.repeatCost

structure Bound {A : Type} (p : Formula A) (bits size : ℕ) : Prop where
  quad : p.quadratic bits
  small : p.size ≤ size

variable {A B F V : Type} {bits m n : ℕ}

theorem Bound.and {p q : Formula A} (h : Bound p bits m) (k : Bound q bits n) :
    Bound (.and p q) bits (merge m n) :=
  ⟨⟨h.quad,k.quad⟩,Nat.add_le_add_right (Nat.add_le_add h.small k.small) 1⟩

theorem Bound.or {p q : Formula A} (h : Bound p bits m) (k : Bound q bits n) :
    Bound (.or p q) bits (merge m n) :=
  ⟨⟨h.quad,k.quad⟩,Nat.add_le_add_right (Nat.add_le_add h.small k.small) 1⟩

theorem Bound.const (b : Bool) : Bound (.const b : Formula A) bits 1 := ⟨trivial,le_rfl⟩

theorem Bound.all {xs : List B} {f : B → Formula A}
    (len : xs.length ≤ n) (p : ∀ x, Bound (f x) bits m) :
    Bound (allOf xs f) bits (times n m) :=
  ⟨quad_all fun x => (p x).quad,(size_all xs f m fun x => (p x).small).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ len) 1)⟩

theorem Bound.some {xs : List B} {f : B → Formula A}
    (len : xs.length ≤ n) (p : ∀ x, Bound (f x) bits m) :
    Bound (someOf xs f) bits (times n m) :=
  ⟨quad_some fun x => (p x).quad,(size_some xs f m fun x => (p x).small).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ len) 1)⟩

theorem bound_testIf {h : Prop} [Decidable h] {f : Unit → Clause F V}
    (e : Bound (f ()) bits m) (pos : 1 ≤ m) : Bound (testIf h f) bits m := by
  unfold testIf
  split
  · exact e
  exact ⟨trivial,pos⟩

theorem bound_together (v : V) (a b : F) : Bound (together v a b) bits 3 := by
  refine ⟨?_,le_rfl⟩
  simp [together,code,Formula.quadratic,Term.bounded,Term.degree]

theorem bound_match (v : V) (a b : F) :
    Bound (ifTogether v a b (samePoint (pt a v) (pt b v))) bits 15 := by
  refine ⟨?_,le_rfl⟩
  simp [ifTogether,ifEqual,samePoint,code,pt,Formula.quadratic,Term.bounded,Term.degree]

theorem bound_depth (v : V) (a b : F) :
    Bound (.and (.lt (depth b) (depth a)) (together v b a)) bits 7 := by
  exact (show Bound (.lt (depth b) (depth a) : Clause F V) bits 3 from
    ⟨⟨by exact Nat.le_succ 1,by exact Nat.le_succ 1,trivial,trivial⟩,le_rfl⟩).and (bound_together _ _ _)

theorem bound_ifTogether {p : Clause F V} (v : V) (a b : F) (k : Bound p bits m) :
    Bound (ifTogether v a b p) bits (merge 3 (merge 3 m)) := by
  refine Bound.or ?_ (Bound.or ?_ k) <;>
    exact ⟨⟨by exact Nat.le_succ 1,by exact Nat.le_succ 1,trivial,trivial⟩,le_rfl⟩

theorem bound_ifSame {p : Clause F V} (v t : V) (a b : F) (k : Bound p bits m) :
    Bound (ifSame (pt a v) (pt b t) p) bits (merge 3 (merge 3 (merge 3 (merge 3 m)))) := by
  refine Bound.or ?_ (Bound.or ?_ (Bound.or ?_ (Bound.or ?_ k))) <;>
    exact ⟨⟨by exact Nat.le_succ 1,by exact Nat.le_succ 1,trivial,trivial⟩,le_rfl⟩

theorem bound_major {a b c : Clause F V} (ha : Bound a bits 33)
    (hb : Bound b bits 33) (hc : Bound c bits 33) :
    Bound (major a b c) bits 169 := (ha.and hb).or ((ha.or hb).and hc)

variable (d : Frame F V)

theorem bound_oriented (f : F) : Bound (oriented d f) bits 17 := by
  refine ⟨?_,le_rfl⟩
  simp [oriented,pt,det,sub,Formula.quadratic,Term.degree,Term.bounded]

theorem bound_positive (v t : V) (a b : F) :
    Bound (positive (direction d v a) (direction d t b)) bits 33 := by
  refine ⟨?_,le_rfl⟩
  simp [positive,pt,det,sub,add,direction,Formula.quadratic,Term.degree,Term.bounded]

theorem bound_nonpos (v t : V) (a b : F) :
    Bound (nonpos (direction d v a) (direction d t b)) bits 33 := by
  refine ⟨?_,le_rfl⟩
  simp [nonpos,pt,det,sub,add,direction,Formula.quadratic,Term.degree,Term.bounded]

theorem bound_ccw (v t u : V) (a b c : F) :
    Bound (ccw (direction d v a) (direction d t b) (direction d u c)) bits 169 :=
  bound_major (bound_positive _ _ _ _ _) (bound_positive _ _ _ _ _) (bound_positive _ _ _ _ _)

theorem bound_ifTurns {p : Clause F V} (v t u : V) (a b c : F) (k : Bound p bits m) :
    Bound (ifTurns (direction d v a) (direction d t b) (direction d u c) p) bits (merge 169 m) :=
  (bound_major (bound_nonpos _ _ _ _ _) (bound_nonpos _ _ _ _ _) (bound_nonpos _ _ _ _ _)).or k

theorem bound_branch [DecidableEq F] [DecidableEq V] (v t : V) (a c b i : F) :
    Bound (branch d v t a c b i) bits 377 := by
  refine bound_testIf ?_ (by decide)
  exact bound_ifTogether _ _ _ (bound_ifTogether _ _ _ (bound_ifSame _ _ _ _
    (bound_ifTurns _ _ _ _ _ _ _ (bound_ifTurns _ _ _ _ _ _ _
      ((Bound.const _).and (bound_together _ _ _))))))

end VertexDecision.PolicyPrint
