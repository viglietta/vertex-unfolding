import Flare
import VertexDecision.KeptScale
import VertexDecision.DiskRational

noncomputable section
namespace Flare
open VertexDecision Stack Sections
open scoped Classical

theorem scale_pieces_iff {V F : Type} (p : V → V3) (uses : F → V → Prop)
    {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (∃ D : Development (FaceOn p uses), D.pieces k) ↔
    (∃ D : Development (FaceOn (Dilation.mul a p) uses), D.pieces k) := by
  constructor
  · rintro ⟨D,h⟩
    exact ⟨Dilation.carry ha D,h⟩
  · rintro ⟨D,h⟩
    have back : Dilation.mul a⁻¹ (Dilation.mul a p) = p :=
      funext fun _ => inv_smul_smul₀ ha.ne' _
    rw [← back]
    exact ⟨Dilation.carry (inv_pos.mpr ha) D,h⟩

theorem integer_model {V F : Type} [Fintype V] [Fintype F]
    {face : F → V3 → Prop} {p : V → V3} {uses : F → V → Prop} {adj : V → V → Prop}
    (P : PolyhedralSphere face p uses adj) (h : ∀ i, PointQ (p i)) :
    ∃ z : V → ℤ × ℤ × ℤ,
      let q := ETR.spatial ∘ z
      PolyhedralSphere (FaceOn q uses) q uses adj ∧
      ∀ k, (∃ D : Development face, D.pieces k) ↔
        ∃ D : Development (FaceOn q uses), D.pieces k := by
  have rat {x : ℝ} (hx : ScalarQ x) : x ∈ DiskSection.rationals :=
    RingHom.mem_fieldRange.mpr hx
  obtain ⟨v,e⟩ := DiskSection.rational_input p fun i =>
    ⟨rat (h i).1,rat (h i).2.1,rat (h i).2.2⟩
  have pos : 0 < (Dilation.common v : ℝ) := by exact_mod_cast Dilation.positive v
  refine ⟨Dilation.integer v (Dilation.common v),?_⟩
  dsimp only
  rw [Dilation.cleared,e,P.corners]
  exact ⟨Dilation.sphere pos (P.corners ▸ P),scale_pieces_iff p uses pos⟩

theorem integer_vertex_unfolding_family (n : ℕ) :
    ∃ (z : Slot n → ℤ × ℤ × ℤ)
      (uses : Sheet n → Slot n → Prop) (adj : Slot n → Slot n → Prop),
      let p := ETR.spatial ∘ z
      let face := FaceOn p uses
      PolyhedralSphere face p uses adj ∧
      Fintype.card (Sheet n) = 26*n + 54 ∧
      (∀ f, Fintype.card {x // uses f x} ≤ 12) ∧
      (∃ D : Development face, D.pieces (26*n + 54)) ∧
      (∀ D : Development face, ∀ k, D.pieces k → 2*n + 2 ≤ k) ∧
      (∀ D : Development face, ¬D.connected) := by
  obtain ⟨f,p,u,a,s,r,count,sides,layout,bound,_⟩ := vertex_unfolding_family n
  obtain ⟨z,poly,eq⟩ := integer_model s r
  have lower (D : Development (FaceOn (ETR.spatial ∘ z) u)) (k : ℕ) (h : D.pieces k) :
      2*n + 2 ≤ k := by
    obtain ⟨E,ok⟩ := (eq k).mpr ⟨D,h⟩
    exact bound E k ok
  refine ⟨z,u,a,poly,count,sides,(eq _).mp layout,lower,?_⟩
  intro D hd
  have := lower D 1 (D.one hd)
  omega

end Flare
