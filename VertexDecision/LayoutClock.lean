import VertexDecision.PinClock

namespace VertexDecision.Dyadic.Layout
open DiskSection.Alg Cap Cap.Plates

variable {R : Type} {m : ℕ} (g : Layout R m)

def lowClock (H l : ℚ) (t : Belt R → ℚ × ℚ) (u : Belt R) : Q × Q :=
  let p := t u
  if u.2 = 0 ∨ u.2 = 1 then
    let a := g.xy u.1
    let b := g.xy (g.along u.1)
    let v := Q.read (g.z u.1)
    let w := Q.read (g.z (g.along u.1))
    let d := Q.read b.1-Q.read a.1
    let s := (Q.read p.1 - Q.read a.1)/d
    (Q.read p.1, Q.read a.2 + s*(Q.read b.2-Q.read a.2) - Q.read l*d*(Q.read H-(v+s*(w-v))))
  else (Q.read p.1,Q.read p.2)

def rowClock (H : ℚ) (f : Belt R → ℚ × ℚ) (k : Fin m) : Input × ℕ :=
  let u := g.index.symm k
  let i := if u.2 = 0 then u.1 else g.along u.1
  let a := f u
  let b := f (g.advance u)
  let dx := Q.read b.1-Q.read a.1
  let dy := Q.read b.2-Q.read a.2
  let c := g.xy i
  let z := g.z i
  let r := (dx*(Q.read c.2-Q.read a.2) - dy*(Q.read c.1-Q.read a.1)) /
    ((dx*dx+dy*dy)*(Q.read H-Q.read z))
  let s := r * Scan.negateQ dy
  (⟨dx.val,dy.val,s.val⟩,dx.cost+dy.cost+s.cost)

def clock (n r b : ℕ) (H a : ℚ) :=
  let t := g.targetClock n
  let q := g.lowClock H (tol (Jet.bits n)^3) (fun v => (t v).1)
  let f := g.rowClock H (fun v => ((q v).1.val,(q v).2.val))
  let a' := rateClock (41*(b+1)) (weight n r) a (fun k => (f k).1)
  let work := ∑ k : Fin m,
    ((t (g.index.symm k)).2 + (q (g.index.symm k)).1.cost +
      (q (g.index.symm k)).2.cost + (f k).2 + 10)
  ((fun v => (t v).1,fun v => a'.1 (g.index v)),work+a'.2)

def layoutBudget (m n b s w : ℕ) :=
  m*(targetBudget n m s + 1 + 50 + 60 + 10)+rateBudget (41*(b+1)) w m

theorem clock_le (n r b : ℕ) (H a : ℚ) :
    (g.clock n r b H a).2 ≤ layoutBudget m n b (Jet.bits n) (weight n r) := by
  have price (l t u) : (g.lowClock H l t u).1.cost ≤ 1 ∧ (g.lowClock H l t u).2.cost ≤ 50 := by
    unfold lowClock
    dsimp only
    split <;> exact ⟨le_rfl,Nat.le_of_ble_eq_true rfl⟩
  have row (f k) : (g.rowClock H f k).2 ≤ 60 := Nat.le_of_ble_eq_true rfl
  simp only [clock,layoutBudget]
  refine Nat.add_le_add ?_ (rateClock_bound _ _ _ _)
  refine le_trans (b:=∑ _ : Fin m, (targetBudget n m (Jet.bits n) + 1 + 50 + 60 + 10))
    (Finset.sum_le_sum ?_) (by simp)
  intro k _
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (targetClock_bound _ _ _) (price _ _ _).1) (price _ _ _).2) (row _ _)) _

theorem clock_eq {U K : Type} {A : Pins U K R} {X pos} {n b : ℕ}
    (h : g.Valid A X pos) (x : ∀ i, SmallRat2 (2*n+1) (X i))
    (r : ℕ) {H a : ℚ} (q : SmallRat b (a:ℝ))
    (s : ∀ u, SmallRat2 (20*(b+1)) (realPair (g.low n H u))) :
    (g.clock n r b H a).1 = (g.label n, g.speeds n r H a) := by
  have l (u : Belt R) :
      let y := g.lowClock H (tol (Jet.bits n)^3) (g.label n) u
      (y.1.val,y.2.val) = g.low n H u := by
    simp only [lowClock,low]
    split <;> rfl
  have z (k : Fin m) :
      SmallRat2 (41*(b+1)) (((g.row n H k).dx:ℝ),((g.row n H k).dy:ℝ)) := by
    unfold row
    simp only [Rat.cast_sub]
    exact ((s (g.advance (g.index.symm k))).sub (s (g.index.symm k))).mono (by omega)
  have a' := rateClock_eq (weight n r) (q.mono (show b ≤ 41*(b+1) by omega)) z
  have eq : (fun k => (g.rowClock H (g.low n H) k).1) = g.row n H := rfl
  simp only [clock,targetClock_eq h x,l,eq,a']
  rfl

end VertexDecision.Dyadic.Layout
