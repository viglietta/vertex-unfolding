import VertexDecision.UniversalCompactBase

noncomputable section
namespace VertexDecision.Universal.Compact
open Flare Regular
set_option maxHeartbeats 650000
set_option Elab.async false

private theorem vertex_test {L : ℝ} (big : 40000 ≤ L) {M : Mask} {i k : Fin 4} {j : Bool}
    (h : Good M i) (active : M k = some j) {z : V2}
    (atCorner : seats L k j z = spin i (apex (1/(10*L)))) :
    11/20/L*|z.1| ≤ z.2 ∧ -9/20 ≤ 17/20/L*z.1 + z.2 := by
  let d := 1/(10*L)
  have lp : 0 < L := by linarith
  have localize (x : V2) (eq : spin k x = spin i (apex d)) : z = inverse L j x := by
    have key := StrictTree.move_injective (iso k) (atCorner.trans eq.symm)
    exact (inverse_left lp j z).symm.trans (congrArg (inverse L j) key)
  have bounds : z.1 = 10*L*(-7/8+rise d) ∧ 10*L*rise d ≤ z.2 := by
    have directions : k = i ∨ k = i+1 ∨ k = i+2 ∨ k = i+3 := by omega
    rcases directions with rfl|rfl|rfl|rfl
    · have e := Option.some.inj (active.symm.trans h.1)
      rw [localize (apex d) rfl,e]
      simp [inverse,Narrow.signX,apex]
      linarith
    · have e := Option.some.inj (active.symm.trans h.2.1)
      have eq (x : V2) : spin (i+1) (spin 3 x) = spin i x := by
        fin_cases i <;> simp [spin,turn,Fin.reduceAdd]
      rw [localize _ (eq _),e]
      constructor
      · simp [inverse,Narrow.signX,spin,turn,apex]
      have small : rise d < 7/8 := by
        have hd := (Regular.small big).cap
        change d ≤ 1/10000 at hd
        have pd : 0 < d := by unfold d; positivity
        unfold rise
        rw [div_lt_iff₀ (by positivity)]
        linarith
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 10*L)
      simp only [apex,spin,Function.comp_apply,turn]
      linarith
    · exact (by rw [h.2.2.1] at active; contradiction)
    have e := Option.some.inj (active.symm.trans h.2.2.2)
    have eq (x : V2) : spin (i+3) (spin 1 x) = spin i x := by
      fin_cases i <;> simp [spin,turn,Fin.reduceAdd]
    rw [localize _ (eq _),e]
    simp [inverse,Narrow.signX,spin,turn,apex]
    constructor <;> linarith
  obtain ⟨a,b⟩ := bounds
  rw [a]
  have t : rise d = 559/(800*L+680) := by
    unfold d rise
    field_simp
    ring
  have lo : rise d < 1/1000 := by
    rw [t,div_lt_iff₀ (by positivity)]
    linarith
  have f : 10*L*rise d = 559/80 - 17/2*rise d := by
    rw [t]
    field_simp
    ring
  have n : -7/8+rise d ≤ 0 := by linarith
  rw [abs_mul,abs_of_nonpos n,abs_of_pos (by positivity : 0 < 10*L)]
  constructor
  · apply le_trans _ b
    rw [f]
    field_simp
    linarith
  apply le_trans _ (add_le_add_right b _)
  rw [f]
  field_simp
  linarith

theorem outer {L : ℝ} (big : 40000 ≤ L) {M : Regular.Mask} {i k : Fin 4} {j : Bool}
    (h : Good M i) (active : M k = some j) :
    Ten.Opening.Roof L ((embed (Regular.pose k j) (Regular.contact k) (Fabric.factor L)) ⁻¹'
      (insert (Regular.move (Regular.spin i (apex (1/(10*L))))) (Regular.outline (1/(10*L)) M))) := by
  have old := Regular.clear big active
  refine ⟨.inr old.atPin,?_,?_⟩
  · rintro z (e|p)
    · rw [Regular.equiv] at e
      exact (vertex_test big h active (StrictTree.move_injective move_rigid e)).1
    exact old.inner z p
  rintro z (e|p)
  · rw [Regular.equiv] at e
    exact (vertex_test big h active (StrictTree.move_injective move_rigid e)).2
  exact old.outer z p

end VertexDecision.Universal.Compact
