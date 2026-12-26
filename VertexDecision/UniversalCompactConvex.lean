import VertexDecision.UniversalCompactBase

noncomputable section
namespace VertexDecision.Universal.Compact
open Flare Regular
open Lock.Plate (StrictSide Perimeter Trail Along)
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
set_option Elab.async false

variable {d : ℝ} {M : Mask} {i : Fin 4} {x y : V2}

theorem estimate (s : Regular.Small d) :
    6*d < rise d ∧ rise d < 7*d := by
  have p := s.pos
  unfold rise
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith only [p,s.cap,mul_le_mul_of_nonneg_left s.cap p.le,sq_nonneg d]

theorem pins (d : ℝ) (k : Fin 4) : spin k pin ∈ shape d := by
  fin_cases k <;> simp [shape,spin]

theorem loop (s : Regular.Small d) :
    Trail (StrictSide (Lock.Plate.corners (shape d))) (shape d) (apex d) := by
  have hp := s.pos
  have hs := s.cap
  have ⟨lo,hi⟩ := estimate s
  have p : 0 < rise d := by linarith
  have a := mul_le_mul_of_nonneg_left hs hp.le
  have b := mul_le_mul_of_nonneg_left hs p.le
  have c := mul_pos hp p
  have e := sq_nonneg d
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,trivial⟩
  all_goals
    intro z hz
    simp only [Lock.Plate.corners,shape,Set.mem_ofPred_eq,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | right; right
        norm_num [apex,spin,pin,turn,Narrow.side,Narrow.profile,Fin.reduceSub,Lock.det]
        all_goals linarith only [hp,hs,lo,hi,p,a,b,c,e]

end VertexDecision.Universal.Compact
