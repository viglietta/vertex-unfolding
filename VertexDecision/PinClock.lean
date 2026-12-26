import VertexDecision.RateClock
import VertexDecision.PricedGrid

namespace VertexDecision.Scan
open Cap Tilt DiskSection.Alg

def negateQ (q : Q) : Q := ⟨-q.val,q.cost+1,q.peak⟩

def planQ (d : ℚ) (n p : P2) : T :=
  let z := Q.read d
  let j := Q.read 1
  let k := Q.read 2
  let a := Q.read n.1
  let b := Q.read n.2
  let s := Q.read p.1
  let t := Q.read p.2
  let w := (a*s+b*t)/(j+z*z*(a*a+b*b))
  let y := t-k*(z*z)*b*w
  (s-k*(z*z)*a*w,y+(j-z*z)*w,
   negateQ ((j-z*z)/(j+z*z))*y+(k*z/(j+z*z))*(k*z*w))

theorem planQ_eq (d : ℚ) (n p : P2) :
    output (planQ d n p) = Tilt.plan d n p := by
  simp only [Tilt.plan,Tilt.ratio,denom,cosine,scale,sq]
  rfl

theorem planQ_le (d : ℚ) (n p : P2) : expense (planQ d n p) ≤ 200 :=
  Nat.le_of_ble_eq_true rfl

variable {U K R : Type} [DecidableEq U] [DecidableEq K]
  (A : Pins U K R) (es : List K) (C : R → P2) (F : U → P2)

def leftClock (i : K) (v : U) :=
  let p := run (A.graph.left i) (without A.graph es i) (es.length+1)
  let q := contains (A.graph.left i) v p.1
  (q.1,p.2+q.2+es.length)

theorem leftClock_eq (i : K) (v : U) :
    (leftClock A es i v).1 = onLeft A.graph es i v := by
  simp only [leftClock,contains_spec,(run_spec _ _ _).1,onLeft]

def leftBudget (k : ℕ) := 2*k*(2*(k+1)*(k+1))+(k+1+1)+k

theorem leftClock_le (i : K) (v : U) :
    (leftClock A es i v).2 ≤ leftBudget es.length := by
  simp only [leftClock,contains_spec,(run_spec _ _ _).1,leftBudget]
  exact Nat.add_le_add_right (Nat.add_le_add (time _ _ _) (Nat.add_le_add_right
    (depth_bound _ _ _) _)) _

def jumpClock (d : ℚ) (x : R) (i : K) :=
  let h := leftClock A es i (A.owner x)
  let p := planQ d (F (A.graph.left i)) (C (A.pin (.inl i)))
  let q := planQ d (F (A.graph.right i)) (C (A.pin (.inr i)))
  (if h.1 then 0 else output p-output q,h.2+expense p+expense q+6)

variable [Fintype K]

def projectionClock (d : ℚ) (x : R) :=
  let f := planQ d (F (A.owner x)) (C x)
  let z := jumpClock A es C F d x
  (output f+(∑ i, (z i).1),expense f+(∑ i, (z i).2)+3)

theorem projectionClock_eq (d : ℚ) (x : R) :
    (projectionClock A es C F d x).1 = projection A es C F d x := by
  simp only [projectionClock,jumpClock,planQ_eq,leftClock_eq,projection]

def projectionBudget (k l : ℕ) := 200+k*(leftBudget l+200+200+6)+3

theorem projectionClock_le (d : ℚ) (x : R) :
    (projectionClock A es C F d x).2 ≤ projectionBudget (Fintype.card K) es.length := by
  simp only [projectionClock,jumpClock,projectionBudget]
  apply Nat.add_le_add_right
  apply Nat.add_le_add (planQ_le _ _ _)
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (leftClock_le A es i (A.owner x)) (planQ_le d (F (A.graph.left i)) (C (A.pin (.inl i)))))
      (planQ_le d (F (A.graph.right i)) (C (A.pin (.inr i))))) 6)).trans (by simp)

end VertexDecision.Scan
