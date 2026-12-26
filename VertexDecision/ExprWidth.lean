import VertexDecision.RootWidth

namespace VertexDecision.Dyadic.Expr
open SmallRoot

def allowance (n : ℕ) : Expr → ℕ
  | .atom _ => 0
  | .neg a | .sqrt a => a.allowance n
  | .add a b | .mul a b => a.allowance n + b.allowance n
  | .inv a => a.allowance n + budget n a.rank + 1

def peak (n m : ℕ) : Expr → ℕ
  | .atom x => width x
  | .neg a => max (a.peak n m) (width (a.neg.timed n m).1)
  | .add a b => max (max (a.peak n (m+1)) (b.peak n (m+1))) (width ((a.add b).timed n m).1)
  | .mul a b =>
    let w := m+budget n a.rank+budget n b.rank+2
    max (max (a.peak n w) (b.peak n w)) (width ((a.mul b).timed n m).1)
  | .inv a =>
    let j := budget n a.rank
    max (a.peak n (m+j+j+2)) (max (width (tol (j+1))) (width (a.inv.timed n m).1))
  | .sqrt a =>
    let w := (m+1)*2
    max (a.peak n w) (sqrtPeak (a.cost n w) (m+1) (a.timed n w).1)

theorem allowance_linear (e : Expr) (n : ℕ) :
    e.allowance n ≤ e.allowance 1*(n+1) := by
  induction e with
  | atom _ => simp [allowance]
  | neg _ ih | sqrt _ ih => exact ih
  | add a b ih ik | mul a b ih ik =>
    simp only [allowance,add_mul]
    exact Nat.add_le_add ih ik
  | inv a ih =>
    simp only [allowance,add_mul]
    exact Nat.add_le_add (Nat.add_le_add ih (budget_mono (by omega) (by omega) _)) (by omega)

variable {n : ℕ} {e : Expr}

theorem timed_size (h : e.ready n) (m : ℕ) : SmallRat (e.cost n m) ((e.timed n m).1:ℝ) := by
  rw [timed_value h]
  exact size h _

theorem peak_le (h : e.ready n) (m : ℕ) :
    e.peak n m ≤ 2^(2*(e.cost n m + e.allowance n + 1)) := by
  have out := width_le (timed_size h m)
  induction e generalizing m with
  | atom x => exact widen (width_le h) (by simp [cost,allowance];omega)
  | neg a ih =>
    rw [peak]
    exact max_le (ih h _ (width_le (timed_size (e:=a) h _))) (widen out (by omega))
  | add a b ih ik =>
    rw [peak]
    refine max_le (max_le ?_ ?_) (widen out (by omega))
    all_goals rw [cost,allowance]
    · exact widen (ih h.1 _ (width_le (timed_size (e:=a) h.1 _))) (by omega)
    exact widen (ik h.2 _ (width_le (timed_size (e:=b) h.2 _))) (by omega)
  | mul a b ih ik =>
    rw [peak]
    refine max_le (max_le ?_ ?_) (widen out (by omega))
    all_goals simp only [cost,allowance]
    · exact widen (ih h.1 _ (width_le (timed_size (e:=a) h.1 _))) (by omega)
    exact widen (ik h.2 _ (width_le (timed_size (e:=b) h.2 _))) (by omega)
  | inv a ih =>
    rw [peak]
    have p (j : ℕ) : SmallRat j (tol j:ℝ) := by rw [tol_cast];exact (SmallRat.power j).inv
    refine max_le ?_ (max_le ?_ (widen out (by omega)))
    all_goals simp only [cost,allowance]
    · exact widen (ih h _ (width_le (timed_size (e:=a) h _))) (by omega)
    exact widen (width_le (p _)) (by omega)
  | sqrt a ih =>
    simp only [peak,cost,allowance]
    exact max_le (widen (ih h _ (width_le (timed_size (e:=a) h _))) (by omega))
      (widen (sqrtPeak_le (timed_size (e:=a) h _) _) (by omega))

end VertexDecision.Dyadic.Expr
