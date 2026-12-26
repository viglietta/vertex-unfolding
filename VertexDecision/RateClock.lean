import VertexDecision.RayClock
import VertexDecision.Trial

namespace VertexDecision.Dyadic
open Cap.WallLine DiskSection.Alg

variable {m : ℕ}

def baseClock (b n : ℕ) (a : ℚ) (v : Input) :=
  let q := Q.read (2 : ℚ) * Q.read a
  let s := q*q/(Q.read v.dx*Q.read v.dx+Q.read v.dy*Q.read v.dy)
  let i := sqrtTrace (6*b+3) (2*n+4) s.val
  (i.1+2*tol (2*n+4),i.2+s.cost+2*n+8)

def baseBudget (b n : ℕ) := (6*b+3+(2*n+4)+5)^2+15+2*n+8

theorem baseClock_bound (b n : ℕ) (a : ℚ) (v : Input) :
    (baseClock b n a v).2 ≤ baseBudget b n := by
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (sqrt_time _ _ _) _) _) _

theorem baseClock_eq {b : ℕ} (n : ℕ) {a : ℚ} (q : SmallRat b (a:ℝ)) {v : Input}
    (x : SmallRat2 b ((v.dx:ℝ),(v.dy:ℝ))) : (baseClock b n a v).1 = base n a v := by
  let d := (2*a)^2/(v.dx*v.dx+v.dy*v.dy)
  have cost : SmallRat (6*b+3) (d:ℝ) := by
    unfold d
    rw [Rat.cast_div,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_add,
      Rat.cast_mul,Rat.cast_mul]
    exact (((SmallRat.two.mul q).pow 2).div x.sq).mono (by omega)
  rw [base,← sqrt_value cost]
  unfold d
  rw [sq]
  rfl

def affineClock (v : Row m → ℚ) (n : ℕ) (i : Fin (trials m)) (k : Row m) :=
  Q.read (v k) + Q.read (slope k) * ((Q.read i.val+Q.read 1)*Q.read (tol (3*n+3*m+14)))

def checkClock (v : Row m → ℚ) (n : ℕ) (i : Fin (trials m)) :=
  let f := affineClock v n i
  (decide (∀ j k, (f j).val = (f k).val → j=k),
    3*n+3*m+16+∑ j, ∑ k, ((f j).cost+(f k).cost+20))

def chooseClock (v : Row m → ℚ) (n : ℕ) :=
  let f i := (checkClock v n i).1
  (((List.finRange (trials m)).find? f).getD ⟨0,Nat.succ_pos _⟩,
    ∑ i, ((checkClock v n i).2 + 1))

theorem chooseClock_eq (v : Row m → ℚ) (n : ℕ) :
    (chooseClock v n).1 = choose v n := rfl

def chooseBudget (n m : ℕ) :=
  trials m*(3*n+3*m+16+(m*4+1)*((m*4+1)*38)+1)

theorem chooseClock_cost (v : Row m → ℚ) (n : ℕ) :
    (chooseClock v n).2 = chooseBudget n m := by
  have x (i k) : (affineClock v n i k).cost = 9 := rfl
  simp [chooseClock,checkClock,x,Row,chooseBudget]

def rateClock (b n : ℕ) (a : ℚ) (f : Fin m → Input) :=
  let u k := baseClock b n a (f k)
  let w : Row m → ℚ
    | none => 0
    | some (k,z,i) => (code 0 z i:ℚ)*(u k).1*(f k).dx - (f k).drift
  let j := chooseClock w n
  (fun k => (u k).1 + delta n (f k) k j.1,
    (∑ k, ((u k).2 + 40)) + j.2 + m*(3*n+3*m+24))

def rateBudget (b n m : ℕ) := m*(baseBudget b n+40) + chooseBudget n m + m*(3*n+3*m+24)

theorem rateClock_eq {b : ℕ} (n : ℕ) {a : ℚ} (q : SmallRat b (a:ℝ)) {f : Fin m → Input}
    (x : ∀ k, SmallRat2 b (((f k).dx:ℝ),((f k).dy:ℝ))) :
    (rateClock b n a f).1 = rate n a f := by
  have e : (fun z : Row m => match z with
    | none => (0:ℚ)
    | some (k,b',i) => (code 0 b' i:ℚ)*(baseClock b n a (f k)).1*(f k).dx - (f k).drift)
      = origins n a f := by
    funext z
    rcases z with _|⟨k,z,i⟩
    · rfl
    simp only [baseClock_eq n q (x k)]
    rfl
  funext k
  simp only [rateClock,e,chooseClock_eq,baseClock_eq n q (x k),rate]

theorem rateClock_bound (b n : ℕ) (a : ℚ) (f : Fin m → Input) :
    (rateClock b n a f).2 ≤ rateBudget b n m := by
  simp only [rateClock,chooseClock_cost,rateBudget]
  refine Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun k _ =>
    Nat.add_le_add_right (baseClock_bound b n a (f k)) 40)).trans (by simp)

end VertexDecision.Dyadic
