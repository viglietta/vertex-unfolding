import Flare.Flatten
import Flare.Unfolding
import Mathlib.Data.Fintype.EquivFin

noncomputable section

namespace Flare.PolyhedralSphere

open Filter

variable {V F : Type} [Fintype V] [Fintype F]
  {face : F → V3 → Prop} {pos : V → V3} {uses : F → V → Prop} {adj : V → V → Prop}

private def strip (M c : ℝ) : Set V2 := {p | c - M ≤ p.1 ∧ p.1 ≤ c + M}

private theorem strip_convex (M c : ℝ) : Convex ℝ (strip M c) := by
  intro x hx y hy a b ha hb h
  have lo := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
  have hi := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
  rw [← add_mul,h,one_mul] at lo hi
  exact ⟨lo,hi⟩

private def center (M : ℝ) (i : ℕ) : ℝ := (2*M+1)*i

private theorem separated {M : ℝ} (hm : 0 < M) {i j : ℕ} (h : i < j) :
    Disjoint (strip M (center M i)) (strip M (center M j)) := by
  have step : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
  have gap := mul_le_mul_of_nonneg_left step (show 0 ≤ 2*M+1 by positivity)
  have strict : center M i + M < center M j - M := by unfold center; linarith
  exact Set.disjoint_left.mpr (fun _ hi hj => (strict.not_ge (hj.1.trans hi.2)))

private theorem bounded (pos : V → V3) (g : F → V3 → V2) :
    ∃ M : ℝ, 0 < M ∧ ∀ f v, |(g f (pos v)).1| ≤ M := by
  have h : ∀ᶠ M : ℝ in atTop, ∀ f v, |(g f (pos v)).1| ≤ M :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  exact ((eventually_gt_atTop (0:ℝ)).and h).exists

variable (m : PolyhedralSphere face pos uses adj)

include m

theorem separate_development :
    ∃ D : Development face, D.pieces (Fintype.card F) ∧
      (∀ f x y, Hull (face f) x → Hull (face f) y →
        sq2 (D.place f x - D.place f y) = sq3 (x - y)) ∧
      ∀ f h, f ≠ h → Disjoint (polygon (face f) (D.place f)) (polygon (face h) (D.place h)) := by
  choose g rigid using m.flatten_hull
  obtain ⟨M,hm,bound⟩ := bounded pos g
  let id := Fintype.equivFin F
  let c (f : F) := center M (id f).val
  let place (f : F) (p : V3) : V2 := g f p + (c f,0)
  have isometry (f : F) (x y : V3) (hx : Hull (face f) x) (hy : Hull (face f) y) :
      sq2 (place f x - place f y) = sq3 (x - y) := by
    simpa only [place, add_sub_add_right_eq_sub] using rigid f x y hx hy
  have inside (f : F) : polygon (face f) (place f) ⊆ strip M (c f) := by
    apply convexHull_min _ (strip_convex _ _)
    rintro _ ⟨p,hp,rfl⟩
    change face f p at hp
    rw [m.corners] at hp
    obtain ⟨v,_,rfl⟩ := hp
    obtain ⟨a,b⟩ := abs_le.mp (bound f v)
    change c f - M ≤ (g f (pos v)).1 + c f ∧ (g f (pos v)).1 + c f ≤ c f + M
    constructor <;> linarith
  have apart (f h : F) (ne : f ≠ h) :
      Disjoint (polygon (face f) (place f)) (polygon (face h) (place h)) := by
    have diff : (id f).val ≠ (id h).val := fun e => ne (id.injective (Fin.ext e))
    apply Disjoint.mono (inside f) (inside h)
    rcases lt_or_gt_of_ne diff with lt | gt
    · exact separated hm lt
    · exact (separated hm gt).symm
  let D : Development face := {
    place := place
    rigid := fun f x y hx hy => isometry f x y (.vertex hx) (.vertex hy)
    apart := fun f h ne => (apart f h ne).mono interior_subset interior_subset
    retained := fun _ _ => False
    contact := fun _ _ h => h.elim }
  refine ⟨D,⟨id,?_⟩,isometry,apart⟩
  intro f h e
  rw [id.injective e]

theorem develop : ∃ D : Development face, D.pieces (Fintype.card F) := by
  obtain ⟨D,h,_⟩ := m.separate_development
  exact ⟨D,h⟩

end Flare.PolyhedralSphere
