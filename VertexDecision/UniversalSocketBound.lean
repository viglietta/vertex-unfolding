import VertexDecision.UniversalSocketRead

noncomputable section
namespace VertexDecision.Universal.SocketBlock
open Flare Bar Bar.Node Piece

theorem radius (up : Bool) (i : Node) :
    ∀ q ∈ corners up i, |q.1| ≤ 110000000 ∧ |q.2| ≤ 110000000 := by
  cases i with
  | arm b j => cases up <;> cases b <;> fin_cases j <;> decide
  | _ => cases up <;> decide

variable {a b : ℤ} {p : XY} {l : ℕ}

theorem rack_small (hp : Short l p) (hb : 0 < b) (q : XY) (u : Bool)
    (x : |q.1| ≤ 110000000) (y : |q.2| ≤ 110000000) (m : b < 2^l) :
    Short (l+72) (point (scale b) (center (scale b) p u) q) := by
  have bound (r : ℤ) (w : |r| ≤ 110000000) :
      |scale b * r| ≤ 220000000000000000000 * b := by
    rw [abs_mul,abs_of_pos (scale_pos hb)]
    unfold scale
    nlinarith
  have j := abs_le.mp (bound _ x)
  have k := abs_le.mp (bound _ y)
  obtain ⟨h,t⟩ := hp
  rw [abs_lt] at h t
  cases u <;> simp [Short,point,center,scale,abs_lt,pow_add] <;>
    unfold scale at j k <;> constructor <;> constructor <;> linarith

theorem raw_small (hb : 0 < b) (hp : Short l p) (m : b < 2^l)
    (n : |a| < 10000000 * 2^l) :
    (board (rhombus a b hb) p).Small (l+72) := by
  let B := board (rhombus a b hb) p
  have check (i : Piece) (q : XY) (hq : q ∈ B.corners i) : Short (l+72) q := by
    cases i with
    | rack up j =>
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
      obtain ⟨x,y⟩ := radius up j z hz
      exact rack_small hp hb _ _ x y m
    | stick =>
      have magnitude := n
      rw [abs_lt] at n
      simp only [B,board,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl <;>
        simp [Short,rhombus,abs_lt,abs_of_pos hb,pow_add] <;> omega
    | cap =>
      simp only [B,board,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl <;>
        simp [Short,firstLeg,lastLeg,scale,abs_of_pos hb,pow_add] <;> omega
  refine ⟨by omega,check,?_⟩
  intro v hv
  obtain ⟨i,j⟩ := marked (rhombus a b hb) p v hv
  exact ⟨check _ _ i,check _ _ j⟩

theorem small (hb : 0 < b) (hp : Short l p) (m : b < 2^l) (n : |a| < 2^l) :
    (fraction a b hb p).Small (l+72) := by
  apply raw_small hb hp m
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 10000000)]
  exact mul_lt_mul_of_pos_left n (by decide)

end VertexDecision.Universal.SocketBlock
