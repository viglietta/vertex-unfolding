import VertexDecision.Belt
import VertexDecision.SurfaceRims

noncomputable section
namespace VertexDecision

namespace Walls.Base
variable {W B U X : Type} {σ : W ≃ W} {τ : X ≃ X}
variable (C : Base σ B U) (e : X ≃ W) (agree : ∀ i, e (τ i) = σ (e i))

def transport (h : ∀ i, e (τ i) = σ (e i)) : Base τ B U where
  floor := C.floor ∘ e
  plate := C.plate
  distinct w v a b ne p q g k := by
    simp only [feet,Function.comp_apply,h] at p q g k
    exact e.injective (C.distinct _ _ _ _ ne p q g k)
  supported w hw := by
    simp only [side,Function.comp_apply,h] at hw ⊢
    exact C.supported _ hw
  short w := by
    simp only [side,Function.comp_apply,h]
    exact C.short _
  transitions w hw := by
    simp only [side,Function.comp_apply,h] at hw ⊢
    exact C.transitions _ hw
  contact u v a ne p q := by
    obtain ⟨w,hw⟩ := C.contact u v a ne p q
    refine ⟨e.symm w,?_⟩
    simp only [side,Function.comp_apply,h,Equiv.apply_symm_apply]
    exact hw
  proper := C.proper

end Walls.Base

namespace Cap.Plates
open scoped Classical
open Relation

variable {U K B R : Type} (A : Plates U K B R)

def start := A.along.symm A.root

def key : Belt R := (A.start,2)
abbrev Label := Nonroot A.key

def special : A.Label := ⟨(A.start,1),fun h =>
  (by decide : (1:Fin 4) ≠ 2) (congrArg Prod.snd h)⟩

def mark : Option A.Label ≃ Belt R where
  toFun x := x.elim A.key Subtype.val
  invFun w := if h : w = A.key then none else some ⟨w,h⟩
  left_inv := by
    rintro (_|⟨x,hx⟩)
    · simp
    · simp [hx]
  right_inv := by
    intro w
    dsimp only
    split
    · rename_i h
      exact h.symm
    · rfl

def walk := A.mark.trans (A.march.trans A.mark.symm)

theorem marked (w : Option A.Label) : A.mark (A.walk w) = A.march (A.mark w) :=
  A.mark.apply_symm_apply _

theorem walk_cyclic [Fintype R] (x y : Option A.Label) : Cyclic A.walk x y := by
  have aux (b : Belt R) (path : Cyclic A.march (A.mark x) b) :
      Cyclic A.walk x (A.mark.symm b) := by
    induction path with
    | refl => rw [Equiv.symm_apply_apply]
    | @tail a c _ h ih =>
      subst c
      apply ih.tail
      apply A.mark.injective
      rw [A.marked,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  simpa using aux _ (A.belt_cycle (A.mark x) (A.mark y))

variable {V T : Type} [Fintype R] (L : Outline V T A.Label)

def bands (agree : ∀ w, L.succ w = A.walk w) : Walls.Base L.perm B U :=
  A.base.transport A.mark (fun w => by
    change A.mark (L.succ w) = _
    rw [agree,A.marked])

variable (agree : ∀ w, L.succ w = A.walk w)

theorem anchor : L.PrivateAnchor A.special (A.bands L agree) (A.owner A.root) := by
  intro w hw x hx j hj
  have bound : x = A.point A.root := by
    change x = A.ground (A.mark w) ∨ x = A.ground (A.mark (L.succ w)) at hx
    rw [agree,A.marked] at hx
    have last : A.along A.start = A.root := A.along.apply_symm_apply _
    rcases hw with rfl|rfl <;> rcases hx with h|h <;> exact h.trans (congrArg A.point last)
  obtain ⟨z,rfl,h⟩ := hj
  exact congrArg A.owner (A.free z (h.trans bound))

theorem floor_onto (onto : Function.Surjective A.point) :
    Function.Surjective (A.bands L agree).floor := by
  intro b
  obtain ⟨x,rfl⟩ := onto b
  refine ⟨A.mark.symm (x,0),?_⟩
  change A.ground (A.mark (A.mark.symm _)) = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem wall_count : Fintype.card (Option A.Label) = Fintype.card R * 4 := by
  rw [Fintype.card_congr A.mark]
  simp [Belt]

end Cap.Plates
end VertexDecision
