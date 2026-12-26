import ValidLine

noncomputable section
namespace Flare.Elimination
open Sections
open scoped Classical
set_option maxHeartbeats 500000

structure Row where
  strict : Bool
  v : Form

def Row.eval (p : Row) (l : Form) := p.v.a*l.a + p.v.b*l.b + p.v.c*l.c + p.v.d*l.d

def add (x y : Form) (t : ℝ) : Form :=
  ⟨x.a+t*y.a,x.b+t*y.b,x.c+t*y.c,x.d+t*y.d⟩

def mix (a b : ℝ) (x y : Row) : Row :=
  ⟨x.strict || y.strict,
    ⟨a*x.v.a+b*y.v.a,a*x.v.b+b*y.v.b,a*x.v.c+b*y.v.c,a*x.v.d+b*y.v.d⟩⟩

theorem eval_add (i : Row) (x y : Form) (t : ℝ) :
    i.eval (add x y t) = i.eval y*t + i.eval x := by simp [Row.eval,add]; ring

theorem eval_mix (i j : Row) (a b : ℝ) (l : Form) :
    (mix a b i j).eval l = a * i.eval l + b * j.eval l := by simp [mix,Row.eval]; ring

def Closed (P : Row → Prop) := ∀ x y, P x → P y → ∀ a b : ℝ, 0 < a → 0 < b → P (mix a b x y)
def Solves (P : Row → Prop) :=
  ∀ xs : List Row, (∀ i ∈ xs, P i) → ∃ l : Form, ∀ i ∈ xs, Good i.strict (i.eval l)

theorem extend {P : Row → Prop} (cl : Closed P) (e : Form)
    (s : Solves (fun i => P i ∧ i.eval e = 0)) : Solves P := by
  intro xs ok
  let y := xs.filter (fun i => decide (i.eval e = 0)) ++
    (xs.filter (fun i => decide (0 < i.eval e))).flatMap (fun i =>
      (xs.filter (fun j => decide (j.eval e < 0))).map (fun j => mix (-j.eval e) (i.eval e) i j))
  have inY (k) : k ∈ y ↔ (k ∈ xs ∧ k.eval e = 0) ∨
      ∃ i, (i ∈ xs ∧ 0 < i.eval e) ∧ ∃ j, (j ∈ xs ∧ j.eval e < 0) ∧ mix (-j.eval e) (i.eval e) i j = k := by
    simp only [y,List.mem_append,List.mem_filter,List.mem_flatMap,List.mem_map,decide_eq_true_eq]
  obtain ⟨l,h⟩ := s y (by
    intro k u
    rcases (inY k).mp u with ⟨r,t⟩|⟨i,⟨a,b⟩,j,⟨c,d⟩,rfl⟩
    · exact ⟨ok _ r,t⟩
    exact ⟨cl i j (ok _ a) (ok _ c) _ _ (neg_pos.mpr d) b,by rw [eval_mix]; ring⟩)
  obtain ⟨t,b⟩ := (line xs (fun _ => True) Row.strict (fun i => i.eval e) (fun i => i.eval l)).mpr (by
    constructor
    · exact fun i hi _ eq => h i ((inY i).mpr (.inl ⟨hi,eq⟩))
    intro i hi j hj _ _ u v
    have a := h _ ((inY _).mpr (.inr ⟨i,⟨hi,u⟩,j,⟨hj,v⟩,rfl⟩))
    rw [eval_mix,neg_mul,add_comm,← sub_eq_add_neg] at a
    exact a)
  exact ⟨add l e t,fun i hi => by rw [eval_add]; exact b i hi trivial⟩

theorem cut {P : Row → Prop} (cl : Closed P) (e : Form) :
    Closed (fun i => P i ∧ i.eval e = 0) := by
  rintro x y ⟨a,b⟩ ⟨c,d⟩ u v up vp
  exact ⟨cl x y a c u v up vp,by simp [eval_mix,b,d]⟩

theorem feasible {P : Row → Prop} (cl : Closed P)
    (ok : ∀ i, P i → (∀ l, i.eval l = 0) → i.strict ≠ true) : Solves P := by
  let x : Form := ⟨1,0,0,0⟩
  let y : Form := ⟨0,1,0,0⟩
  let z : Form := ⟨0,0,1,0⟩
  let t : Form := ⟨0,0,0,1⟩
  apply extend cl x
  apply extend (cut cl x) y
  apply extend (cut (cut cl x) y) z
  apply extend (cut (cut (cut cl x) y) z) t
  intro xs h
  refine ⟨x,?_⟩
  intro i m
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := h i m
  have q : ∀ l, i.eval l = 0 := by
    simp [Row.eval,x,y,z,t] at b c d e
    intro l
    simp [Row.eval,b,c,d,e]
  exact ⟨(q x).symm.le,fun w => (ok i a q w).elim⟩

end Flare.Elimination
