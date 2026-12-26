import VertexDecision.PinTilt
import VertexDecision.DiskReduction

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Tilt Outline DiskSection
open scoped Classical

variable {U K R : Type} (A : Pins U K R)

def printFace (g : R → V2) (u : U) := convexHull ℝ {z | ∃ x, A.owner x = u ∧ g x = z}

structure Copy (C g : R → V2) : Prop where
  rigid : ∀ x y, A.owner x = A.owner y → sq2 (g x - g y) = sq2 (C x - C y)
  apart : ∀ u v, u ≠ v → Disjoint (_root_.interior (A.printFace g u)) (_root_.interior (A.printFace g v))
  pin : ∀ k, g (A.pin (.inl k)) = g (A.pin (.inr k))

def Paper (C : R → V2) := ∃ g, A.Copy C g

def congruent (C : R → V2) (b : A.Bottom → V3) :=
  ∀ x y, A.owner x = A.owner y →
    sq3 (b (A.point x) - b (A.point y)) = sq2 (C x - C y)

variable {A} {C g : R → V2} {b : A.Bottom → V3}

theorem base_corner (u : U) (p : V3) :
    A.baseFace b u p ↔ ∃ x, A.owner x = u ∧ b (A.point x) = p := by
  constructor
  · rintro ⟨t,⟨x,e,rfl⟩,rfl⟩
    exact ⟨x,e,rfl⟩
  · rintro ⟨x,e,rfl⟩
    exact ⟨A.point x,⟨x,e,rfl⟩,rfl⟩

theorem at_corner (f : U → V3 → V2) (h : ∀ x, f (A.owner x) (b (A.point x)) = g x) (u : U) :
    polygon (A.baseFace b u) (f u) = A.printFace g u := by
  unfold polygon printFace
  congr 1
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨x,rfl,rfl⟩ := (base_corner _ _).mp hp
    exact ⟨x,rfl,(h x).symm⟩
  · rintro ⟨x,rfl,rfl⟩
    exact ⟨_,(base_corner _ _).mpr ⟨x,rfl,rfl⟩,h x⟩

theorem Copy.realize (h : A.Copy C g) (m : A.congruent C b) :
    ∃ f : U → V3 → V2, ∀ x, f (A.owner x) (b (A.point x)) = g x := by
  let f (u : U) (p : V3) : V2 :=
    if e : ∃ x, A.owner x = u ∧ b (A.point x) = p then g e.choose else 0
  refine ⟨f,?_⟩
  intro x
  have e : ∃ y, A.owner y = A.owner x ∧ b (A.point y) = b (A.point x) := ⟨x,rfl,rfl⟩
  rw [show f (A.owner x) (b (A.point x)) = g e.choose by unfold f; rw [dite_eq_left e]]
  have sq : sq2 (g e.choose - g x) = 0 := by
    rw [h.rigid _ _ e.choose_spec.1,← m _ _ e.choose_spec.1,e.choose_spec.2,sub_self]
    simp [sq3,dot3]
  apply sub_eq_zero.mp
  exact Prod.ext (by change (g e.choose - g x).1 = 0; unfold sq2 dot2 at sq; nlinarith [sq_nonneg (g e.choose - g x).2])
    (by change (g e.choose - g x).2 = 0; unfold sq2 dot2 at sq; nlinarith [sq_nonneg (g e.choose - g x).1])

variable {V T : Type} {r : T} {sel : Nonroot r → Fin 3}
  {pos : CoreV V A.plates.Label A.Bottom sel → V3}

theorem original_iff (m : A.congruent C (outlineFloor pos)) : A.Original sel pos ↔ A.Paper C := by
  let b := outlineFloor pos
  constructor
  · rintro ⟨d,_,j⟩
    let g (x : R) := d.place (A.owner x) (b (A.point x))
    refine ⟨g,?_,?_,?_⟩
    · intro x y e
      unfold g
      rw [e,d.rigid,← m _ _ e]
      · exact (base_corner _ _).mpr ⟨x,e,rfl⟩
      · exact (base_corner _ _).mpr ⟨y,rfl,rfl⟩
    · intro u v ne
      have rep := at_corner (b := b) (A := A) (g := g) d.place (fun _ => rfl)
      rw [← rep,← rep]
      exact d.apart u v ne
    · intro k
      unfold g
      rw [A.first,A.second,← A.joint]
      exact j k
  · rintro ⟨g,h⟩
    obtain ⟨f,e⟩ := h.realize m
    have j (k : K) : f (A.graph.left k) (b (A.point (A.pin (.inl k)))) =
        f (A.graph.right k) (b (A.point (A.pin (.inl k)))) := by
      rw [← A.first,← A.second,e,h.pin,A.joint,e]
    have k (i : K) : ∃ p, A.baseFace b (A.graph.left i) p ∧ A.baseFace b (A.graph.right i) p ∧
        f (A.graph.left i) p = f (A.graph.right i) p :=
      ⟨_,(base_corner _ _).mpr ⟨_,A.first i,rfl⟩,
        (base_corner _ _).mpr ⟨_,A.second i,congrArg b (A.joint i).symm⟩,j i⟩
    refine ⟨⟨f,?_,?_,A.graph.Adj,?_⟩,A.tree.1,j⟩
    · intro u p q hp hq
      obtain ⟨x,rfl,rfl⟩ := (base_corner _ _).mp hp
      obtain ⟨y,hy,rfl⟩ := (base_corner _ _).mp hq
      rw [e,← hy,e,h.rigid _ _ hy.symm,← m _ _ hy.symm]
    · intro u v ne
      have h' := h.apart u v ne
      rw [← at_corner f e,← at_corner f e] at h'
      exact h'
    · rintro u v ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact k i
      · obtain ⟨p,hp,hq,eq⟩ := k i
        exact ⟨p,hq,hp,eq.symm⟩

end VertexDecision.Cap.Pins
