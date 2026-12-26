import VertexDecision.DyadicError

namespace VertexDecision.Dyadic
open SmallRoot

inductive Expr where
  | atom (x : ℚ)
  | neg (a : Expr)
  | add (a b : Expr)
  | mul (a b : Expr)
  | inv (a : Expr)
  | sqrt (a : Expr)

namespace Expr

noncomputable def val : Expr → ℝ
  | .atom x => x
  | .neg a => - a.val
  | .add a b => a.val+b.val
  | .mul a b => a.val*b.val
  | .inv a => a.val⁻¹
  | .sqrt a => Real.sqrt a.val

def ready (n : ℕ) : Expr → Prop
  | .atom x => SmallRat n x
  | .neg a => a.ready n
  | .add a b => a.ready n ∧ b.ready n
  | .mul a b => a.ready n ∧ b.ready n
  | .inv a => a.ready n
  | .sqrt a => a.ready n

def rank : Expr → ℕ
  | .atom _ => 1
  | .neg a => a.rank
  | .add a b => addCost a.rank b.rank
  | .mul a b => prodCost a.rank b.rank
  | .inv a => a.rank
  | .sqrt a => sqrtCost a.rank

def run (n m : ℕ) : Expr → ℚ
  | .atom x => x
  | .neg a => - a.run n m
  | .add a b => a.run n (m+1) + b.run n (m+1)
  | .mul a b =>
    let w := m + budget n a.rank + budget n b.rank + 2
    a.run n w * b.run n w
  | .inv a =>
    let j := budget n a.rank
    recInv j (a.run n (m+j+j+2))
  | .sqrt a => root (m+1) (a.run n ((m+1)*2))

def cost (n m : ℕ) : Expr → ℕ
  | .atom _ => n
  | .neg a => a.cost n m
  | .add a b => a.cost n (m+1) + b.cost n (m+1) + 1
  | .mul a b =>
    let w := m + budget n a.rank + budget n b.rank + 2
    a.cost n w + b.cost n w
  | .inv a =>
    let j := budget n a.rank
    a.cost n (m+j+j+2)
  | .sqrt a => a.cost n ((m+1)*2) + (m+1) + (m+1)

variable {n m : ℕ} {e : Expr}

theorem bound (h : e.ready n) : SmallRoot n e.rank e.val := by
  induction e with
  | atom x => exact SmallRoot.ofRat h
  | neg a ih => exact (ih h).neg
  | add a b ih ik => exact (ih h.1).add (ik h.2)
  | mul a b ih ik => exact (ih h.1).mul (ik h.2)
  | inv a ih => exact (ih h).inv
  | sqrt a ih => exact (ih h).sqrt

theorem accurate (h : e.ready n) (m : ℕ) : |(e.run n m:ℝ)-e.val| ≤ (2^m:ℝ)⁻¹ := by
  induction e generalizing m with
  | atom x => simp [run,val]
  | neg a ih =>
    rw [run,val,Rat.cast_neg,neg_sub_neg,abs_sub_comm]
    exact ih h m
  | add a b ih ik =>
    rw [run,val,Rat.cast_add,add_sub_add_comm,← half m]
    exact (abs_add_le _ _).trans (add_le_add (ih h.1 _) (ik h.2 _))
  | mul a b ih ik =>
    simp only [run,val,Rat.cast_mul]
    exact mul_error (bound (e:=a) h.1).le (bound (e:=b) h.2).le (ih h.1 _) (ik h.2 _)
  | inv a ih =>
    exact inv_error (bound (e:=a) h).gap (ih h _)
  | sqrt a ih => exact sqrt_error (ih h _)

theorem size (h : e.ready n) (m : ℕ) : SmallRat (e.cost n m) (e.run n m:ℝ) := by
  induction e generalizing m with
  | atom x => exact h
  | neg a ih => rw [run,Rat.cast_neg];exact (ih h _).neg
  | add a b ih ik => rw [run,Rat.cast_add];exact (ih h.1 _).add (ik h.2 _)
  | mul a b ih ik =>
    simp only [run,Rat.cast_mul]
    exact (ih h.1 _).mul (ik h.2 _)
  | inv a ih =>
    simp only [run, recInv]
    split
    · rw [Rat.cast_zero];exact SmallRat.zero _
    rw [Rat.cast_inv]
    exact (ih h _).inv
  | sqrt a ih => exact root_cost (ih h _) _

end Expr
end VertexDecision.Dyadic
