import VertexDecision.DiskDiameter
import VertexDecision.DiskGraft

noncomputable section
namespace VertexDecision.DiskStrict
open Flare DiskSection

variable {D G F : Type} [Fintype F] {M q δ B t : ℝ} {N : ℕ}
    {walls : G → V3 → Prop} {rim : D → Fin 3 → V3} {rank : D → ℝ}
    {b : Batch D} {Y : Set V2} {p : V2} {face : F → V3 → Prop}

theorem local_diameter (valid : b.Valid M q walls rim rank) (frame : Frames walls rim)
    (dp : 0 < δ) (small : ∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ δ^2)
    (far : ∀ d, 2*M*δ ≤ b.t d)
    (tips : ∀ d, ∃ j : Fin 29, b.W d = (b.chart d).candidate q (1000*M*b.t d) j)
    (tp : 0 < t) (i : G ⊕ D × DiskMap.Panel)
    (lower : ∀ d k, i = .inr (d,k) → b.t d ≤ t) :
    ∀ x y, b.faces walls i x → b.faces walls i y → sq3 (x-y) ≤ (δ + 4000*M*t)^2 := by
  have mp : 0 < M := by linarith only [valid.space.big]
  intro x y hx hy
  rcases i with f|⟨d,k⟩
  · exact (small f x y hx hy).trans (pow_le_pow_left₀ dp.le
      (le_add_of_nonneg_right (by positivity)) 2)
  have h := valid.envelope frame dp small d (far d) (tips d) k
  have le : 3100*(M*b.t d) ≤ δ + 4000*M*t := by
    linarith only [dp,mul_pos mp tp,mul_le_mul_of_nonneg_left (lower d k rfl) mp.le]
  exact ((h x hx).distance (h y hy)).trans
    (pow_le_pow_left₀ (by have := valid.positive d; positivity) le 2)

structure PlacedBranch (b : Batch D) (walls : G → V3 → Prop) (Y : Set V2) (p : V2) (t : ℝ)
    (N : ℕ) {F : Type} [Fintype F] (face : F → V3 → Prop) where
  dev : Development face
  conn : dev.connected
  index : F
  foot : V3
  start : face index foot
  base : dev.place index foot = p
  count : Fintype.card F ≤ N
  cover : Y ⊆ ⋃ i, polygon (face i) (dev.place i)
  origin : F → G ⊕ D × DiskMap.Panel
  source : ∀ i x, face i x → b.faces walls (origin i) x
  lower : ∀ i d k, origin i = .inr (d,k) → b.t d ≤ t

def PlacedBranch.size (h : PlacedBranch b walls Y p t N face)
    (valid : b.Valid M q walls rim rank) (frame : Frames walls rim)
    (dp : 0 < δ) (small : ∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ δ^2)
    (far : ∀ d, 2*M*δ ≤ b.t d)
    (tips : ∀ d, ∃ j : Fin 29, b.W d = (b.chart d).candidate q (1000*M*b.t d) j)
    (tp : 0 < t) (budget : (N:ℝ)*δ ≤ B) : BranchSize Y p B M t N face := by
  refine ⟨h.dev,h.conn,h.index,h.foot,h.start,h.base,h.count,fun _ => δ,fun _ => dp.le,?_,?_,h.cover⟩
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have l : (Fintype.card F:ℝ) ≤ N := by exact_mod_cast h.count
    exact (mul_le_mul_of_nonneg_right l dp.le).trans budget
  intro i x y hx hy
  exact local_diameter valid frame dp small far tips tp (h.origin i)
    (h.lower i) x y (h.source i x hx) (h.source i y hy)

end VertexDecision.DiskStrict
