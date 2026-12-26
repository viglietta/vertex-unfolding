import VertexDecision.UniversalJawRepair

noncomputable section
namespace VertexDecision.Universal.Jaw
open Flare Ten.End

variable {d δ : ℝ}

set_option maxHeartbeats 1800000 in
theorem lower_base (a : Range d δ) (left : Bool) : Base (H d δ) (lower d left) := by
  refine ⟨a.bend_pos,a.unit,?_,?_⟩
  · intro i
    cases left <;> fin_cases i <;>
      norm_num [lower,jawR,jawL,front,lip,rise,Tight,Fin.reduceFinMk,abs_le,abs_of_pos a.pos] <;>
      linarith only [a.pos,a.small]
  intro i j
  cases left <;> fin_cases i <;> fin_cases j <;>
    norm_num [lower,jawR,jawL,front,lip,rise,Plane.det,Fin.reduceFinMk,Fin.reduceAdd] <;>
    linarith only [a.bend_d,a.pos,a.small]

theorem strict (a : Range d δ) (left : Bool) : Strict (outline d δ left) :=
  (lower_base a left).strict a.positive a.frac_bound
    (show Laws (if left then lowerR else lowerL) by
      cases left
      · exact lowerL_laws
      exact lowerR_laws) (by decide)

theorem wide (a : Range d δ) (left : Bool) :
    ExceedsWidth (body (outline d δ left)) (36/25) := by
  apply width (y:=23/8) a (by norm_num)
  · convert inside (outline d δ left) 0 using 1
    cases left <;> simp [outline,lower,jawR,jawL,front,lowerR,lowerL,expand,shape,frac,at_zero]
  · convert inside (outline d δ left) 3 using 1
    cases left <;> simp [outline,lower,jawR,jawL,front,lowerR,lowerL,expand,shape,frac,at_zero]
  convert inside (outline d δ left) (tip left) using 1
  cases left <;> simp [tip,outline,lower,jawR,jawL,front,lowerR,lowerL,expand,shape,frac,at_zero]

theorem short (a : Range d δ) (left : Bool) :
    sq2 (outline d δ left 7 - outline d δ left 6) < (5*τ δ)^2 := by
  have p := sq_pos_of_pos a.positive
  cases left
  · refine lt_of_le_of_lt (segment_bound a (lower d false) lowerL_laws 6) ?_
    norm_num [lowerL,finish,frac,lower,jawL,front,sq2,dot2,Fin.reduceFinMk,Fin.reduceAdd]
    linarith only [p]
  refine lt_of_le_of_lt (segment_bound a (lower d true) lowerR_laws 6) ?_
  norm_num [lowerR,finish,frac,lower,jawR,front,sq2,dot2,Fin.reduceFinMk,Fin.reduceAdd]
  linarith only [p]

end VertexDecision.Universal.Jaw
