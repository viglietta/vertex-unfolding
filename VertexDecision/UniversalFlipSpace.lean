import VertexDecision.UniversalFlip

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Tilt Relation
open scoped Classical

variable {U K R : Type} (A : Pins U K R) (b : U → Bool)

def reprint (C : R → P2) (x : R) : P2 :=
  ((C x).1,if b (A.owner x) then -(C x).2 else (C x).2)

theorem reprint_first (C : R → P2) (x : R) :
    (real2 (A.reprint b C x)).1 = (real2 (C x)).1 := rfl

theorem reprint_sq (C : R → P2) {x y : R} (e : A.owner x = A.owner y) :
    sq2 (real2 (A.reprint b C x) - real2 (A.reprint b C y)) =
      sq2 (real2 (C x) - real2 (C y)) := by
  cases h : b (A.owner y) <;> simp [reprint,e,h,real2,sq2,dot2]
  ring

theorem reprint_direct (C : R → P2) (h : A.ConvexRows (real2 ∘ C)) :
    (A.reorient b).ConvexRows (real2 ∘ A.reprint b C) := by
  intro x y e l r
  change A.owner x = A.owner y at e
  rw [A.next_corner] at r ⊢
  cases a : b (A.owner x)
  · simp only [a,Bool.false_eq_true,ite_false] at r ⊢
    simpa [reprint,A.stays,← e,a] using h x y e l r
  simp only [a,ite_true] at r ⊢
  have g := h (A.along.symm x) y ((A.prev_stays x).trans e) r (by simpa using l)
  rw [Equiv.apply_symm_apply] at g
  convert g using 1
  simp [reprint,Cell.turn,Plane.det,A.prev_stays,← e,a,real2]
  ring

def parity (k : Bool) (v : V2) : V2 := (v.1,if k then -v.2 else v.2)

theorem reprint_width (C : R → P2) (u : U) {w : ℝ}
    (h : ExceedsWidth (A.nominal C u) w) :
    ExceedsWidth ((A.reorient b).nominal (A.reprint b C) u) w := by
  intro v ok
  have t : sq2 (parity (b u) v) = 1 := by
    cases b u <;> simpa [parity,sq2,dot2] using ok
  obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,g⟩ := h _ t
  refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
  convert g using 1
  cases a : b u <;> simp [dot2,parity,real2,reprint,hx,hy,a]
  ring

theorem reprint_prototype {C : R → P2} {P : A.Ancestry} {w : U → ℝ}
    (h : Prototype P C w) :
    Prototype (A.rerooted b P) (A.reprint b C) w := by
  refine ⟨A.reprint_direct b C h.faces,h.incoming,
    fun u => ⟨(h.width u).1,A.reprint_width b C u (h.width u).2⟩,?_⟩
  intro x u f
  rw [reprint_first,reprint_first,A.next_corner]
  unfold touches at f
  rw [A.next_corner] at f
  split
  · rename_i a
    rw [ite_eq_left a] at f
    rw [abs_sub_comm]
    have q : A.touches (A.along.symm x) u := by
      rw [touches,Equiv.apply_symm_apply]
      exact Or.symm f
    simpa only [Equiv.apply_symm_apply] using h.span _ u q
  rename_i a
  rw [ite_eq_right a] at f
  exact h.span _ _ f

theorem reprint_paper (C : R → P2) :
    (A.reorient b).Paper (real2 ∘ A.reprint b C) ↔ A.Paper (real2 ∘ C) := by
  constructor
  · rintro ⟨g,d⟩
    refine ⟨g,fun x y e => ?_,d.apart,d.pin⟩
    exact (d.rigid x y e).trans (A.reprint_sq b C e)
  rintro ⟨g,d⟩
  refine ⟨g,fun x y e => ?_,d.apart,d.pin⟩
  exact (d.rigid x y e).trans (A.reprint_sq b C e).symm

end VertexDecision.Cap.Pins
