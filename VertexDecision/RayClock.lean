import VertexDecision.ExprClock
import VertexDecision.DyadicProgram

namespace VertexDecision.Dyadic
open Cap Cap.Plates

def Expr.blank : Expr → Expr
  | .atom _ => .atom 0
  | .neg a => .neg a.blank
  | .add a b => .add a.blank b.blank
  | .mul a b => .mul a.blank b.blank
  | .inv a => .inv a.blank
  | .sqrt a => .sqrt a.blank

theorem Expr.blank_rank (e : Expr) : e.blank.rank = e.rank := by
  induction e <;> simp_all [blank,rank]

theorem Expr.blank_cost (e : Expr) (n m : ℕ) : e.blank.cost n m = e.cost n m := by
  induction e generalizing m <;> simp_all [blank,cost,blank_rank]

theorem Expr.blank_fee (e : Expr) (n m : ℕ) : e.blank.fee n m = e.fee n m := by
  induction e generalizing m <;> simp_all [blank,fee,blank_rank,blank_cost]

def template (i : Fin 4) := ray (id : Unit → Unit) id id (fun _ => 0) ((),i)

def rayFactor : ℕ := ∑ i : Fin 4, ((template i).1.fee 1 1 + (template i).2.fee 1 1)

variable {R : Type} {k : ℕ}

theorem template_eq (a b c : R → R) (p : R → ℚ × ℚ) (v : Belt R) :
    let t := ray a b c p v
    (t.1.blank,t.2.blank) = template v.2 := by
  rcases v with ⟨x,i⟩
  rcases phases i with rfl|rfl|rfl|rfl <;> rfl

theorem ray_fees (a b c : R → R) (p : R → ℚ × ℚ) (v : Belt R) :
    let t := ray a b c p v
    t.1.fee 1 1+t.2.fee 1 1 ≤ rayFactor := by
  intro t
  refine le_trans (b:=(template v.2).1.fee 1 1+(template v.2).2.fee 1 1) ?_ ?_
  · rw [← template_eq a b c p v]
    simp only [Expr.blank_fee]
    exact le_rfl
  unfold rayFactor
  exact Finset.single_le_sum (f:=fun i => (template i).1.fee 1 1 + (template i).2.fee 1 1)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ v.2)

def shiftClock (i : Fin k) (n m : ℕ) (x : ℚ) (e : Expr) : ℚ × ℕ :=
  let v := e.timed n (3*m+1)
  (mark i (3*m+1) (x+tol m*v.1),v.2+(7*m+2*k+20))

theorem shiftClock_eq (i : Fin k) {n : ℕ} (m : ℕ) (x : ℚ) {e : Expr} (h : e.ready n) :
    (shiftClock i n m x e).1 = shift i n m x e := by
  simp only [shiftClock,shift,Expr.timed_value h]

namespace Layout

def targetClock (g : Layout R k) (n : ℕ) (v : Belt R) : (ℚ × ℚ) × ℕ :=
  let t := ray g.along g.back g.twin g.xy v
  let p := g.xy (if v.2 = 0 then v.1 else g.along v.1)
  let x := shiftClock (g.index v) (2*n+1) (Jet.bits n) p.1 t.1
  let y := shiftClock (g.index v) (2*n+1) (Jet.bits n) p.2 t.2
  ((x.1,y.1),x.2+y.2+100)

def targetBudget (n k m : ℕ) :=
  rayFactor * (2*n+1+(3*m+1)+1)^2+2*(7*m+2*k+20)+100

theorem targetClock_bound (g : Layout R k) (n : ℕ) (v : Belt R) :
    (g.targetClock n v).2 ≤ targetBudget n k (Jet.bits n) := by
  let t := ray g.along g.back g.twin g.xy v
  have p := Nat.mul_le_mul_right ((2*n+1+(3*Jet.bits n+1)+1)^2)
    (ray_fees g.along g.back g.twin g.xy v)
  rw [add_mul] at p
  have a := Nat.add_le_add (t.1.timed_bound (2*n+1) (3*Jet.bits n+1))
    (t.2.timed_bound (2*n+1) (3*Jet.bits n+1))
  have s := a.trans p
  simp only [targetClock,shiftClock,targetBudget]
  unfold t at s
  omega

theorem targetClock_eq {U K : Type} {A : Cap.Pins U K R} {X pos}
    {g : Layout R k} (h : g.Valid A X pos) {n : ℕ} (x : ∀ b, SmallRat2 (2*n+1) (X b))
    (v : Belt R) : (g.targetClock n v).1 = g.label n v := by
  have q := ray_models (A:=A) (p:=g.xy) x h.site v
  simp only [targetClock,label,targets,h.next,h.prev,h.pair,shiftClock_eq _ _ _ q.valid.1,
    shiftClock_eq _ _ _ q.valid.2]

end Layout
end VertexDecision.Dyadic
