import VertexDecision.SkeletonChart
import VertexDecision.GridCompute

namespace VertexDecision.Scan
open Cap Tilt

variable {U K R : Type} [DecidableEq U] (A : Pins U K R)
    (o : R) (es : List K)

def history :=
  let r := A.owner o
  let E := pins A.graph A.pin es
  let a := run r E (es.length+1)
  let f := fun x => if x = r then (0,r,(o,o)) else read r (o,o) a.1 x
  (f,a.2)

theorem history_ok :
    (history A o es).1 = pathInfo A o es ∧
    (history A o es).2 ≤ (2*es.length)*(2*(es.length+1)*(es.length+1)) := by
  have a := run_spec (A.owner o) (pins A.graph A.pin es) (es.length+1)
  rw [pins_size] at a
  refine ⟨?_,a.2⟩
  unfold history
  dsimp only
  rw [a.1]
  rfl

def roll (root : U) (parent : U → U) (turn : U → ℚ) (L : ℚ) :
    ℕ → U → P2 × ℕ
  | 0,_ => ((0,1),0)
  | k+1,x =>
    if x = root then ((0,1),0)
    else
      let b := roll root parent turn L k (parent x)
      ((b.1.1+b.1.2*turn x,b.1.2/L),b.2+3)

theorem roll_ok (root : U) (parent : U → U) (turn : U → ℚ) (L : ℚ) (k : ℕ) (x : U) :
    (roll root parent turn L k x).1 = bands root parent turn L k x ∧
    (roll root parent turn L k x).2 ≤ 3*k := by
  induction k generalizing x with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ k ih =>
    rw [roll,bands]
    split
    · exact ⟨rfl,Nat.zero_le _⟩
    · obtain ⟨a,b⟩ := ih (parent x)
      simp only [a,Nat.mul_succ]
      exact ⟨trivial,Nat.add_le_add_right b _⟩

end VertexDecision.Scan
