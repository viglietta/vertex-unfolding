import VertexDecision.UniversalSouthWalls

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Tilt
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K R : Type} {A : Pins U K R} {C : R → P2} {w : U → ℝ}
    {P : A.Ancestry}

def halfTurn (A : Pins U K R) (v : U) (C : R → P2) (x : R) :=
  if A.owner x = v then - C x else C x

theorem half_sq (v : U) {x y : R} (eq : A.owner x = A.owner y) :
    sq2 (real2 (A.halfTurn v C x) - real2 (A.halfTurn v C y)) =
      sq2 (real2 (C x) - real2 (C y)) := by
  by_cases h : A.owner y = v <;> simp [halfTurn,eq,h,sq2,dot2,real2]
  ring

theorem half_width (v u : U) {d : ℝ} (h : ExceedsWidth (A.nominal C u) d) :
    ExceedsWidth (A.nominal (A.halfTurn v C) u) d := by
  intro a e
  by_cases k : u = v
  · obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,g⟩ := h (-a) (by simpa [sq2,dot2] using e)
    refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
    convert g using 1
    simp [dot2,halfTurn,real2,hx,hy,k]
    ring
  obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,g⟩ := h a e
  refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
  simpa only [halfTurn,hx,hy,ite_eq_right k] using g

theorem Prototype.spin_root (h : Prototype P C w) (dx : A.DistinctX (real2 ∘ C)) :
    Prototype P (A.halfTurn P.root C) w ∧ A.DistinctX (real2 ∘ A.halfTurn P.root C) := by
  refine ⟨⟨?_,?_,fun v => ⟨(h.width v).1,half_width _ _ (h.width v).2⟩,?_⟩,?_⟩
  · intro x y e a b
    have f := h.faces x y e a b
    by_cases k : A.owner y = P.root
    · convert f using 1
      simp [Function.comp_apply,halfTurn,A.stays,e,k,real2,Cell.turn,Plane.det]
      ring
    simpa only [Function.comp_apply,halfTurn,A.stays,e,ite_eq_right k] using f
  · intro v k x e b
    simpa only [Function.comp_apply,halfTurn,P.host,e,ite_eq_right k] using h.incoming v k x e b
  · intro x v t
    have f := h.span x v t
    by_cases e : A.owner x = P.root
    · simp only [halfTurn,A.stays,e,ite_true,real2,Prod.fst_neg,Rat.cast_neg] at *
      rwa [neg_sub_neg,abs_sub_comm]
    simpa only [halfTurn,A.stays,ite_eq_right e] using f
  intro x y e a
  by_cases k : A.owner y = P.root
  · simpa [Function.comp_apply,halfTurn,e,k,real2] using dx x y e a
  simpa only [Function.comp_apply,halfTurn,e,ite_eq_right k] using dx x y e a

def Descends (A : Pins U K R) (C : R → P2) :=
  (real2 (C A.root)).2 < (real2 (C A.plates.start)).2

theorem down {F : U → P2} [Fintype K] (e : A.Descends C) :
    (A.solid C F 0 (A.point A.plates.start)).2.2 < (A.solid C F 0 (A.point A.root)).2.2 := by
  have t : A.owner A.plates.start = A.owner A.root :=
    (A.stays A.plates.start).symm.trans (congrArg A.owner (A.along.apply_symm_apply _))
  rw [A.solid_site,A.solid_site,t]
  simp only [spatial,compress,layout,Links.place,Tilt.start,Prod.snd_add,add_lt_add_iff_right,neg_lt_neg_iff]
  exact e

end VertexDecision.Cap.Pins
