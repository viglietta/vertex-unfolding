import VertexDecision.Emitter

namespace VertexDecision.Emitter
open ETR
variable {F V : Type} {p : Input F V} {l m b : ℕ}

def Bounded (l b : ℕ) (o : Output F V) :=
  o.1.quadratic (l+1) ∧ o.1.size ≤ o.2 ∧ o.2 ≤ b

theorem Bounded.mono {o : Output F V} (a : Bounded l m o) (h : m ≤ b) :
    Bounded l b o := ⟨a.1,a.2.1,a.2.2.trans h⟩

theorem Bounded.collect {I : Type} (any : Bool) (xs : List I) (f : I → Output F V)
    (h : ∀ i, Bounded l b (f i)) :
    Bounded l ((b+3)*xs.length+3) (Emitter.collect any xs f) := by
  induction xs with
  | nil =>
    exact ⟨trivial,show 1 ≤ 3 by decide,by simp [Emitter.collect]⟩
  | cons x xs ih =>
    have a := h x
    rw [List.length_cons,Nat.mul_succ]
    have low := a.2.1
    have up := a.2.2
    have t := ih.2.1
    have r := ih.2.2
    unfold Emitter.collect at t r
    cases any <;> refine ⟨⟨a.1,ih.1⟩,?_,?_⟩ <;>
      simp only [Emitter.collect,List.foldr_cons,Formula.size,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

theorem Code.bounds [DecidableEq F] [DecidableEq V] (c : Code) (q : c.degree ≤ 2)
    (co : CoordBound p.coord l) (rows : ∀ i, (p.row i).length ≤ m) (s : State F V) :
    Bounded l (c.cost p.faces.length m) (c.run p s) := by
  induction c generalizing s with
  | same | root | meet => exact ⟨trivial,show 1 ≤ 4 by decide,le_rfl⟩
  | eq a b | le a b | lt a b =>
    have x := Arith.spec (s := s) a co
    have y := Arith.spec (s := s) b co
    obtain ⟨ha,hb⟩ := max_le_iff.mp q
    exact ⟨⟨x.1.trans_le ha,y.1.trans_le hb,x.2.1,y.2.1⟩,
      Nat.add_le_add_right (Nat.add_le_add x.2.2 y.2.2) 1,le_rfl⟩
  | and a b x y | or a b x y =>
    obtain ⟨ha,hb⟩ := max_le_iff.mp q
    have r := x ha s
    have t := y hb s
    exact ⟨⟨r.1,t.1⟩,Nat.add_le_add_right (Nat.add_le_add r.2.1 t.2.1) 1,
      Nat.add_le_add_right (Nat.add_le_add r.2.2 t.2.2) 1⟩
  | faces any dst c h =>
    exact Bounded.collect _ _ _ (fun i => h q (s.setF dst i))
  | row any src dst c h =>
    exact (Bounded.collect any (p.row (s.face src)) _ (fun i => h q (s.setV dst i))).mono
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (rows _)) _)

end VertexDecision.Emitter
