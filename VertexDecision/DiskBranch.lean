import VertexDecision.DiskStrictClear
import VertexDecision.DiskBridgeContact

noncomputable section
namespace VertexDecision.DiskStrict
open Flare Branches DiskSection

private theorem interval {x y u a b r : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (e : a+b=1)
    (l : |x-u| ≤ r) (h : |y-u| ≤ r) : |a*x+b*y-u| ≤ r := by
  have eq : a*x+b*y-u = a*(x-u)+b*(y-u) := by linear_combination u*e
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg p,abs_of_nonneg q]
  apply (add_le_add (mul_le_mul_of_nonneg_left l p) (mul_le_mul_of_nonneg_left h q)).trans
  rw [← add_mul,e,one_mul]

theorem square_convex (t : ℝ) (x : V2) : Convex ℝ (square t x) := by
  intro y hy z hz a b p q e
  exact ⟨interval p q e hy.1 hz.1,interval p q e hy.2 hz.2⟩

variable {F : Type} [Fintype F] {face : F → V3 → Prop} {p : V2} {t B M r : ℝ} {N : ℕ}

structure BranchSize (Y : Set V2) (p : V2) (B M r : ℝ) (N : ℕ)
    {F : Type} [Fintype F] (face : F → V3 → Prop) where
  dev : Development face
  conn : dev.connected
  index : F
  foot : V3
  start : face index foot
  base : dev.place index foot = p
  count : Fintype.card F ≤ N
  core : F → ℝ
  pos : ∀ i, 0 ≤ core i
  budget : ∑ i, core i ≤ B
  diameter : ∀ i x y, face i x → face i y → sq3 (x-y) ≤ (core i + 4000*M*r)^2
  cover : Y ⊆ ⋃ i, polygon (face i) (dev.place i)

theorem BranchSize.inside {Y : Set V2} (k : BranchSize Y p B M r N face)
    (mp : 0 < M) (tp : 0 < t) (rp : 0 < r) (cost : B+4000*(N:ℝ)*M*r < t/8) :
    Y ⊆ square t p := by
  let w (i : F) := k.core i + 4000*M*r
  have pos (i) : 0 ≤ w i := add_nonneg (k.pos i) (by positivity)
  have size : (∑ i, w i) ≤ t/8 := by
    unfold w
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have lim : (Fintype.card F : ℝ) ≤ N := by exact_mod_cast k.count
    linarith only [k.budget,cost,mul_le_mul_of_nonneg_right lim
      (show 0 ≤ 4000*M*r by positivity)]
  intro y h
  obtain ⟨i,m⟩ := Set.mem_iUnion.mp (k.cover h)
  refine convexHull_min ?_ (square_convex t p) m
  rintro _ ⟨x,e,rfl⟩
  have g := size_from_diameters w pos k.diameter k.dev k.conn k.start i x e
  rw [k.base] at g
  exact disk_subset tp p (g.trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => pos j)) size 2))

end VertexDecision.DiskStrict
