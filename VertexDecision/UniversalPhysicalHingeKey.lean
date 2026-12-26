import VertexDecision.UniversalContactElbow
import VertexDecision.UniversalSupplyZones
import VertexDecision.NarrowFork

noncomputable section
namespace VertexDecision.Universal.PhysicalHinge
open Flare Trace Trace.Build
open VertexDecision.Universal.Lattice (Member rate read unit)
open Ten Ten.Contact Ten.End
open Lock

variable {d δ s h : ℝ} {p b o l r : V2} {u : ℤ}

def leaf (d : ℝ) : Fin 7 → V2
  | 0 => Narrow.profile (d/10) 0
  | 1 => Narrow.profile (d/10) 1
  | 2 => Narrow.profile (d/10) 2
  | 3 => Narrow.profile (d/10) 3
  | 4 => (21/25,0)
  | 5 => (0,21/25)
  | 6 => (-21/25,0)

set_option maxHeartbeats 950000 in
theorem leaf_strict (a : Range d δ) : Strict (leaf d) := by
  have c : CCW (leaf d) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [leaf,Narrow.profile,Plane.det,Fin.reduceFinMk,Fin.reduceAdd] <;>
      linarith only [a.pos,a.small]
  refine ⟨c,?_,by decide⟩
  rw [Set.ncard_range_of_injective (c.distinct (by decide))]
  simp

theorem leaf_box (a : Range d δ) (i : Fin 7) :
    |(leaf d i).1| ≤ 21/25 ∧ |(leaf d i).2| ≤ 7/8 ∧
      (i ≠ 2 → -(7/8) < (leaf d i).2) := by
  fin_cases i <;> norm_num [leaf,Narrow.profile,abs_le] <;>
    repeat' first | apply And.intro | linarith only [a.pos,a.small]

theorem leaf_center (d : ℝ) (x : V2) (k : Slide.Near (1/5) x) :
    x ∈ convexHull ℝ (Set.range (leaf d)) := by
  have v (j) : leaf d j ∈ convexHull ℝ (Set.range (leaf d)) :=
    subset_convexHull ℝ _ (Set.mem_range_self _)
  have i := abs_le.mp k.1
  have j := abs_le.mp k.2
  have z (k) := convex_convexHull ℝ (Set.range (leaf d)) (v 2) (v k)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  apply Shape.triangle (convex_convexHull ℝ _) (z 6) (z 4) (v 5) <;>
    norm_num [Plane.det,leaf,Narrow.profile] <;> linarith only [i,j]

end VertexDecision.Universal.PhysicalHinge
