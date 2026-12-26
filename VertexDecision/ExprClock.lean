import VertexDecision.RootClock

namespace VertexDecision.Dyadic.Expr
open SmallRoot

def timed (n m : ℕ) : Expr → ℚ × ℕ
  | .atom x => (x,1)
  | .neg a =>
    let x := a.timed n m
    (-x.1,x.2+1)
  | .add a b =>
    let x := a.timed n (m+1)
    let y := b.timed n (m+1)
    (x.1+y.1,x.2+y.2+2)
  | .mul a b =>
    let w := m + budget n a.rank + budget n b.rank + 2
    let x := a.timed n w
    let y := b.timed n w
    (x.1*y.1,x.2+y.2+40)
  | .inv a =>
    let j := budget n a.rank
    let x := a.timed n (m+j+j+2)
    (recInv j x.1,x.2+(j+30))
  | .sqrt a =>
    let x := a.timed n ((m+1)*2)
    let q := sqrtTrace (a.cost n ((m+1)*2)) (m+1) x.1
    (q.1,x.2+q.2+3)

def fee (n m : ℕ) : Expr → ℕ
  | .atom _ => 1
  | .neg a => a.fee n m+1
  | .add a b => a.fee n (m+1)+b.fee n (m+1)+2
  | .mul a b =>
    let w := m + budget n a.rank + budget n b.rank + 2
    a.fee n w+b.fee n w+40
  | .inv a =>
    let j := budget n a.rank
    a.fee n (m+j+j+2)+(j+30)
  | .sqrt a => a.fee n ((m+1)*2)+(a.cost n ((m+1)*2)+(m+1)+5)^2+3

theorem timed_value {e : Expr} {n : ℕ} (h : e.ready n) (m : ℕ) :
    (e.timed n m).1 = e.run n m := by
  induction e generalizing m with
  | atom _ => rfl
  | neg a ih => simp only [timed,run,ih h]
  | add a b ih ik => simp only [timed,run,ih h.1,ik h.2]
  | mul a b ih ik => simp only [timed,run,ih h.1,ik h.2]
  | inv a ih => simp only [timed,run,ih h]
  | sqrt a ih =>
    simp only [timed,run,ih h]
    exact sqrt_value (size (e:=a) h ((m+1)*2)) (m+1)

theorem timed_fee (e : Expr) (n m : ℕ) : (e.timed n m).2 ≤ e.fee n m := by
  induction e generalizing m with
  | atom _ => exact le_rfl
  | neg a ih => exact Nat.add_le_add_right (ih _) _
  | add a b ih ik => exact Nat.add_le_add_right (Nat.add_le_add (ih _) (ik _)) _
  | mul a b ih ik => exact Nat.add_le_add_right (Nat.add_le_add (ih _) (ik _)) _
  | inv a ih => exact Nat.add_le_add_right (ih _) _
  | sqrt a ih => exact Nat.add_le_add_right (Nat.add_le_add (ih _) (sqrt_time _ _ _)) _

theorem fee_mono {n m a b d : ℕ} (e : Expr) (h : n ≤ a*d) (k : m ≤ b*d) (p : 1 ≤ d) :
    e.fee n m ≤ e.fee a b * d^2 := by
  have pp : d ≤ d^2 := by nlinarith
  have pc (i : ℕ) : i ≤ i*d^2 := by simpa using Nat.mul_le_mul_left i (p.trans pp)
  have succ {r s : ℕ} (v : r ≤ s*d) : r+1 ≤ (s+1)*d := by rw [add_mul];omega
  have z {r s : ℕ} (v : r ≤ s*d) (u w : ℕ) : r + budget n u + budget n w + 2 ≤
      (s + budget a u + budget a w + 2) * d := by
    simp only [add_mul]
    have := budget_mono h p u
    have := budget_mono h p w
    omega
  induction e generalizing m b with
  | atom x => exact pc 1
  | neg x ih =>
    simp only [fee,add_mul]
    exact Nat.add_le_add (ih k) (pc _)
  | add x y ih ik =>
    simp only [fee,add_mul]
    exact Nat.add_le_add (Nat.add_le_add (ih (succ k)) (ik (succ k))) (pc _)
  | mul x y ih ik =>
    simp only [fee,add_mul]
    exact Nat.add_le_add (Nat.add_le_add (ih (z k _ _)) (ik (z k _ _))) (pc _)
  | inv x ih =>
    simp only [fee,add_mul]
    exact Nat.add_le_add (ih (z k x.rank x.rank)) (Nat.add_le_add
      ((budget_mono h p _).trans (Nat.mul_le_mul_left _ pp)) (pc _))
  | sqrt x ih =>
    simp only [fee]
    rw [add_mul _ _ (d^2),add_mul _ _ (d^2),← mul_pow]
    have i : (m+1)*2 ≤ (b+1)*2*d := by rw [mul_right_comm];have := succ k;omega
    refine Nat.add_le_add (Nat.add_le_add (ih i) (Nat.pow_le_pow_left ?_ 2)) (pc _)
    rw [add_mul _ _ d,add_mul _ _ d]
    exact Nat.add_le_add (Nat.add_le_add (x.cost_mono h i p) (succ k)) (by omega)

theorem timed_bound (e : Expr) (n m : ℕ) :
    (e.timed n m).2 ≤ e.fee 1 1 * (n+m+1)^2 :=
  (e.timed_fee n m).trans (e.fee_mono (by omega) (by omega) (by omega))

end VertexDecision.Dyadic.Expr
