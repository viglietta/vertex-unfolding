import VertexDecision.FrameClock

namespace VertexDecision.Scan
open Tilt Cap

variable {U R : Type} [DecidableEq U] [DecidableEq R] [Fintype U] [Fintype R]
    (own : R → U) (C : R → P2) (sig : Signs) (B : ℚ)
    (root : U) (parent : U → U) (port : U → R)

def normalRun :=
  let d := roll root parent (signed own C sig B ∘ port) (B+5+4*Fintype.card R)
    (Fintype.card U)
  (fun x => ((d x).1.1,(d x).1.2-1),∑ x : U, ((d x).2 + 1))

theorem normalRun_ok :
    (normalRun own C sig B root parent port).1 = normals own C sig B root parent port ∧
    (normalRun own C sig B root parent port).2 ≤ Fintype.card U*(3*Fintype.card U+1) := by
  have h := roll_ok root parent (signed own C sig B ∘ port) (B+5+4*Fintype.card R)
    (Fintype.card U)
  constructor
  · funext x
    simp only [normalRun,normals,(h x).1]
  · exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      Nat.add_le_add_right (h i).2 1)).trans_eq (by simp)

end VertexDecision.Scan
