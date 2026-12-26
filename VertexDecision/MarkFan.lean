import VertexDecision.Prepared

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Plane Cell Separation
open scoped Classical


theorem switch (a b c : V2) : Cell.turn b a c = -Cell.turn a b c := by
  simp [Cell.turn,det]
  ring

theorem oppose {a b c : V2} (u : Cell.turn a b c ≠ 0) : Cell.turn a c b ≠ 0 := by
  rw [Cell.rotate,switch,← Cell.rotate a b c]
  exact neg_ne_zero.mpr u

theorem between_mix (p a : V3) (t : Depth) : Along (xy p) (xy a) (xy (mix p a t.val)) := by
  refine ⟨_,t.lo,t.hi,?_⟩
  ext <;> simp [mix,xy] <;> ring

theorem Pattern.fan (p : Pattern) {a b c : V3} (z : ℝ)
    (tri : Cell.turn (xy a) (xy b) (xy c) ≠ 0) :
    Fan (xy (p.apex a b c z)) (xy a) (xy b) (xy c) ∨
    Fan (xy (p.apex a b c z)) (xy b) (xy a) (xy c) := by
  let d := xy (p.apex a b c z)
  have x : Cell.turn d (xy a) (xy b) = p.toward.val * Cell.turn (xy a) (xy b) (xy c) := by
    simp [d,xy,apex,mix,Cell.turn,det]
    ring
  have y : Cell.turn d (xy b) (xy c) =
      ((1-p.toward.val)*(1-p.side.val)) * Cell.turn (xy a) (xy b) (xy c) := by
    simp [d,xy,apex,mix,Cell.turn,det]
    ring
  have t : Cell.turn d (xy c) (xy a) =
      ((1-p.toward.val)*p.side.val) * Cell.turn (xy a) (xy b) (xy c) := by
    simp [d,xy,apex,mix,Cell.turn,det]
    ring
  rcases lt_or_gt_of_ne tri with e|e
  · right
    have rev (a b : V2) : Cell.turn d b a = -Cell.turn d a b := by
      rw [Cell.rotate d b a,switch,← Cell.rotate]
    refine ⟨?_,?_,?_⟩
    · rw [rev,x]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg p.toward.lo e)
    · rw [rev,t]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos p.toward.rest p.side.lo) e)
    · rw [rev,y]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos p.toward.rest p.side.rest) e)
  left
  refine ⟨?_,?_,?_⟩
  · rw [x]
    exact mul_pos p.toward.lo e
  · rw [y]
    exact mul_pos (mul_pos p.toward.rest p.side.rest) e
  rw [t]
  exact mul_pos (mul_pos p.toward.rest p.side.lo) e

variable {p a b c u v w x y z : V2}

theorem middle (base : Fan p a b c) (hu : Along p a u)
    (hv : Along p b v) (hx : Along p u x) (hy : Along p v y) :
    Cell.turn u p y ≠ 0 ∧ Cell.turn a v x ≠ 0 ∧ Cell.turn p x y ≠ 0 ∧
    Cell.turn b u y ≠ 0 ∧ Cell.turn v p x ≠ 0 := by
  have uv := turn_second (turn_along base.1 hu) hv
  have lx : Along a p x := by
    obtain ⟨l,h,n,rfl⟩ := hx
    obtain ⟨s,k,e,rfl⟩ := hu
    apply Along.reverse
    refine ⟨l*s,mul_pos h k,(mul_lt_of_lt_one_left k n).trans e,?_⟩
    ext <;> simp <;> ring
  have ly : Along b p y := by
    obtain ⟨l,h,n,rfl⟩ := hy
    obtain ⟨s,k,e,rfl⟩ := hv
    apply Along.reverse
    refine ⟨l*s,mul_pos h k,(mul_lt_of_lt_one_left k n).trans e,?_⟩
    ext <;> simp <;> ring
  refine ⟨?_,?_,(turn_second (turn_along uv hx) hy).ne',?_,?_⟩
  · rw [switch]
    exact neg_ne_zero.mpr (turn_second uv hy).ne'
  · have av := turn_second base.1 hv
    rw [Cell.rotate] at av
    exact (turn_second av lx).ne'
  · apply oppose
    have ub := turn_along base.1 hu
    rw [Cell.rotate,Cell.rotate] at ub
    exact (turn_along ub ly).ne'
  · rw [Cell.rotate]
    exact (turn_along uv hx).ne'

theorem all_high (base : Fan p a b c) (hu : Along p a u)
    (hv : Along p b v) (hw : Along p c w)
    (hx : Along w u x) (hy : Along w v y) (hz : Along w c z) :
    Cell.turn u z y ≠ 0 ∧ Cell.turn a v x ≠ 0 ∧ Cell.turn c x y ≠ 0 ∧
    Cell.turn b u y ≠ 0 ∧ Cell.turn v z x ≠ 0 := by
  obtain ⟨_,_,fu,fv,fx,fy,fz⟩ := five_cuts base hu hv hw hx hy hz
  exact ⟨oppose fx.total.ne',fu.total.ne',fz.total.ne',oppose fv.total.ne',fy.total.ne'⟩


end VertexDecision.Cap.Patch
