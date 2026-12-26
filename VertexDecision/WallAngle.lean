import VertexDecision.Flipped

noncomputable section
namespace VertexDecision.Angle
open Flare Flare.Plane

def cross (rev : Bool) (u v : V2) : ℝ := if rev then det v u else det u v

theorem antisymmetric (rev : Bool) (u v : V2) : cross rev u v = -cross rev v u := by
  cases rev <;> simp [cross,det] <;> ring

@[simp] theorem same (rev : Bool) (u : V2) : cross rev u u = 0 := by
  simp [cross,det,mul_comm]

theorem identity (rev : Bool) (n y r b : V2) :
    dot2 n r * cross rev y b =
      dot2 n y * cross rev r b + dot2 n b * cross rev y r := by
  cases rev <;> simp [cross,dot2,det] <;> ring

variable {I : Type}

structure Fan (rev : Bool) (n b : V2) (y r : I → V2) : Prop where
  positive : 0 < dot2 n b
  turn : ∀ i, 0 < cross rev (y i) (r i)
  no_cross : ∀ i, 0 < cross rev (y i) b → 0 < cross rev (r i) b
  advance : ∀ i, 0 < dot2 n (r i) → ∃ j, y j = r i

namespace Fan

variable {rev : Bool} {n b : V2} {y r : I → V2} (h : Fan rev n b y r)
include h

theorem clear [Finite I] (i : I) (above : 0 < cross rev (y i) b)
    (front : 0 < dot2 n (y i)) : False := by
  classical
  let s : Set I := {j | 0 < cross rev (y j) b ∧ 0 < dot2 n (y j)}
  let score (j : I) := dot2 n (y j)/cross rev (y j) b
  let mset := (Set.toFinite s).toFinset
  have iff (a) : a ∈ mset ↔ a ∈ s := Set.Finite.mem_toFinset _
  obtain ⟨k,km,maxi⟩ := Finset.exists_max_image mset score ⟨i,(iff i).mpr ⟨above,front⟩⟩
  have m := (iff k).mp km
  obtain ⟨hk,ht⟩ := m
  have u := h.no_cross k hk
  have step : dot2 n (y k)*cross rev (r k) b < dot2 n (r k)*cross rev (y k) b := by
    rw [identity rev n (y k) (r k) b]
    exact lt_add_of_pos_right _ (mul_pos h.positive (h.turn k))
  have pos : 0 < dot2 n (r k) := pos_of_mul_pos_left ((mul_pos ht u).trans step) hk.le
  obtain ⟨j,a⟩ := h.advance k pos
  have mem : j ∈ s := by unfold s; simp [a,u,pos]
  have lt : score k < score j := by
    unfold score
    rw [a]
    exact (div_lt_div_iff₀ hk u).mpr step
  exact lt.not_ge (maxi j ((iff j).mpr mem))

theorem exterior [Finite I] (i : I) {x : V2}
    (near : 0 ≤ cross rev (y i) x) (far : 0 ≤ cross rev x (r i))
    (above : 0 < cross rev x b) (front : 0 < dot2 n x) : False := by
  have endPos : 0 < cross rev (r i) b := by
    by_contra! revsign
    have start : cross rev (y i) b ≤ 0 := le_of_not_gt fun k => (h.no_cross i k).not_ge revsign
    have id : cross rev (y i) (r i) * cross rev x b =
        cross rev (y i) x * cross rev (r i) b + cross rev x (r i) * cross rev (y i) b := by
      cases rev <;> simp [cross,det] <;> ring
    exact (mul_pos (h.turn i) above).not_ge
      (id.trans_le (add_nonpos (mul_nonpos_of_nonneg_of_nonpos near revsign)
        (mul_nonpos_of_nonneg_of_nonpos far start)))
  have pos : 0 < dot2 n (r i) := by
    apply pos_of_mul_pos_left _ above.le
    rw [identity]
    exact add_pos_of_pos_of_nonneg (mul_pos front endPos) (mul_nonneg h.positive.le far)
  obtain ⟨j,a⟩ := h.advance i pos
  exact h.clear j (a.symm ▸ endPos) (a.symm ▸ pos)

end Fan
end VertexDecision.Angle
