import VertexDecision.UniversalSweepTile

noncomputable section
namespace VertexDecision.Universal.Regular.Space
open Flare
open Lock.Plate (StrictSide Perimeter Trail)
open Trace.Build (Leads follow)
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option Elab.async false
open scoped Classical
variable {a b c e : Mode} {δ r : ℝ} {x y : V2}

variable {M : Mask}

def budget (M : Mask) (z : V2) : ℝ :=
  if Free (M 0) (M 1) (M 2) (M 3) (z+pin) then 1 else 6/25

theorem reserve (M : Mask) (z : V2) : 6/25 ≤ budget M z ∧ budget M z ≤ 1 := by
  unfold budget; split <;> norm_num

theorem pin_limit {i : Fin 4} {j : Bool} (g : M i = some j) :
    budget M (contact i) = 6/25 := by
  rw [budget,contact,move,sub_add_cancel,ite_eq_right]
  intro e
  suffices M i = none by rw [g] at this; cases this
  fin_cases i
  · exact e.1 rfl
  · exact e.2.1 rfl
  · exact e.2.2.1 rfl
  exact e.2.2.2 rfl

theorem pinned (s : Small δ) (i : Fin 4) :
    Leads (-axis i) (contact i) (outline δ M) := by
  rw [contour,at_side i]
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩ e
  have d := low s (show p ∈ region δ (M i) (M (i+1)) (M (i+2)) (M (i+3)) from hp)
    (by rintro rfl; exact e rfl)
  have l (z : V2) : dot2 (-axis i) (move (spin i z)) = z.2 - dot2 (-axis i) pin := by
    fin_cases i <;> simp [axis,spin,turn,dot2,move] <;> ring
  rw [contact,l,l]
  exact sub_lt_sub_right d _

theorem span (i : Fin 4) (h : Near r x y) :
    |dot2 (-axis i) (move x) - dot2 (-axis i) (move y)| < r := by
  obtain ⟨a,b⟩ := h
  rw [abs_lt] at a b ⊢
  fin_cases i <;> simp [axis,spin,turn,dot2,move] <;>
    constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem between (s : Small δ) (hx : x ∈ area δ M) (hy : y ∈ area δ M)
    (e : StrictSide (outline δ M) (move x) (move y)) :
    Gap (M 0) (M 1) (M 2) (M 3) x y := by
  have p : StrictSide (area δ M) x y := by
    intro z hz
    have u := e _ (move_point hz)
    simpa only [move,sub_left_inj,sub_sub_sub_cancel_right] using u
  have b : (stock δ M).head? = some (start δ (M 0)) := by
    unfold stock tile
    cases M 0 <;> rfl
  exact follow (convex s) b (around s) hx hy p

theorem fits (s : Small δ) (M : Mask) (i : Fin 4) :
    Lens.Fits (rim δ M) 1 1 (budget M) (-axis i) := by
  refine ⟨?_,?_,zero_lt_one,⟨1,zero_lt_one,width_at,by simp⟩,zero_lt_one,?_⟩
  · fin_cases i <;> norm_num [axis,spin,turn] <;> scalar_closure
  · fin_cases i <;> norm_num [axis,sq2,dot2,spin,turn]
  change ∀ x ∈ outline δ M, ∀ y ∈ outline δ M, StrictSide (outline δ M) x y → _
  intro x hx y hy g
  rw [contour] at hx hy
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  rcases between s hx hy g with a|⟨a,l,r⟩
  · exact (span i a).trans_le (le_min (reserve M _).1 (reserve M _).1)
  simpa only [budget,move,sub_add_cancel,ite_eq_left l,ite_eq_left r,min_self] using
    (show |dot2 (-axis i) (move x) - dot2 (-axis i) (move y)| < (1:ℝ) from span i a)

end VertexDecision.Universal.Regular.Space
