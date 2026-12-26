import VertexDecision.UniversalOpenJoint
import VertexDecision.UniversalRunVerified

noncomputable section
namespace VertexDecision.Universal.Stock
open Flare Tilt Ten Connector Branches
open VertexMachine.UniversalRun (receiver boundary)
namespace Built
set_option maxHeartbeats 800000

variable {m : ℕ} {L : ℚ}

theorem face {n : ℕ} (p : Fin n → P2) (f : Fin n → V2) (h : ∀ i, real2 (p i) = f i) :
    cloud ((List.finRange n).map p) = Set.range f := by
  ext z
  simp [cloud,h]

theorem body (L : ℚ) (m : ℕ) :
    shown L m (.inl false) = Opening.center L := by
  simp only [shown,boundary,show ∀ t : List P2, cloud t.reverse = cloud t by
    intro t; ext; simp [cloud]]
  exact face _ _ (base_real L)

theorem shape (L : ℚ) (m : ℕ) (j : Bool) (i : Fin (m+3)) :
    shown L m (.inr (j,i)) = Opening.raw m L j i.val := by
  simp only [shown,boundary,show ∀ t : List P2, cloud t.reverse = cloud t by
    intro t; ext; simp [cloud]]
  unfold polygon Opening.raw Opening.row
  split_ifs
  · exact face _ _ (end_real L j)
  · exact face _ _ (shifted_real Shape.Vdata L j)
  · exact face _ _ (shifted_real Shape.Udata L j)
  exact face _ _ lead_real

theorem roof (big : (40000:ℚ) ≤ L) : Opening.Roof L (cloud (receiver L)) := by
  have p : 0 < (L:ℝ) := by exact_mod_cast (by linarith : 0 < L)
  constructor
  · exact ⟨(0,0),by simp [receiver],by ext <;> simp [real2]⟩
  all_goals
    rintro _ ⟨s,hs,rfl⟩
    simp only [receiver,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [real2,abs_mul,abs_of_pos p] <;> (try field_simp) <;> linarith

theorem socket (L : ℚ) (m : ℕ) (a : ℕ → Turn) (j : Bool) :
    Opening.layout m L a false j (m+3) 0 = real2 (sidePin L j) := by
  rw [sidePin,← chart L j]
  cases j <;> simp [Opening.layout,Opening.side,Opening.move,Opening.draw,Opening.push,
    Opening.place,Opening.reach,end_real,localize,plate] <;> rfl

end Built
end VertexDecision.Universal.Stock
