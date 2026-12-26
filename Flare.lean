import Flare.Sphere
import Flare.Sides
import Flare.SectionsHull
import Flare.SeparateLayout

noncomputable section
namespace Flare
open Stack Sections
open scoped Classical

theorem vertex_unfolding_family (n : ℕ) :
    ∃ (face : Sheet n → V3 → Prop) (pos : Slot n → V3)
      (uses : Sheet n → Slot n → Prop) (adj : Slot n → Slot n → Prop),
      PolyhedralSphere face pos uses adj ∧
      (∀ x, PointQ (pos x)) ∧
      Fintype.card (Sheet n) = 26*n + 54 ∧
      (∀ f, Fintype.card {x // uses f x} ≤ 12) ∧
      (∃ D : Development face, D.pieces (26*n + 54)) ∧
      (∀ D : Development face, ∀ k, D.pieces k → 2*n + 2 ≤ k) ∧
      (∀ D : Development face, ¬D.connected) := by
  obtain ⟨m,q,⟨h⟩⟩ := Body.exists_body n
  have bound (D : Development m.face) (k : ℕ) (p : D.pieces k) : 2*n+2 ≤ k :=
    m.lower h D.layout k (D.transfer p)
  have count : Fintype.card (Sheet n) = 26*n + 54 := by
    rw [Fintype.card_sum,Fintype.card_prod,facet_count,vertex_count]
    exact (linear_count n).1
  refine ⟨m.face,m.pointAt,Uses m.b.o,Adjoins m.b.o,m.sphere,q,count,sides m.b.o,?_,bound,?_⟩
  · rw [← count]
    exact m.sphere.develop
  · intro D hd
    have := bound D 1 (D.one hd)
    omega

end Flare
