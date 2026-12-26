import Flare.Surface

noncomputable section

namespace Flare.PolyhedralSphere

open Sections

private theorem coefficient (a b c : ℝ) (h : 0 < a^2 + b^2 + c^2) :
    ∃ r : ℝ, r^2 * (a^2 + b^2) + 2*r*c = 1 := by
  let t := Real.sqrt (a^2 + b^2 + c^2)
  have ht : 0 < t := Real.sqrt_pos.mpr h
  have tt : t^2 = a^2 + b^2 + c^2 := Real.sq_sqrt h.le
  have root : ∃ k : ℝ, k ≠ 0 ∧ k^2 - 2*k*c = a^2 + b^2 := by
    by_cases h₀ : 0 ≤ c
    · exact ⟨c+t,(add_pos_of_nonneg_of_pos h₀ ht).ne',by linear_combination tt⟩
    · exact ⟨c-t,by linarith,by linear_combination tt⟩
  obtain ⟨k,hk,eq⟩ := root
  refine ⟨1/k,?_⟩
  field_simp
  linarith only [eq]

private def project (l : Form) (r : ℝ) (p : V3) : V2 :=
  (p.1 - r*l.a*p.2.2, p.2.1 - r*l.b*p.2.2)

private theorem isometry (l : Form) (r : ℝ)
    (h : r^2 * (l.a^2 + l.b^2) + 2*r*l.c = 1) (p q : V3)
    (hp : l.atPt p = 0) (hq : l.atPt q = 0) :
    sq2 (project l r p - project l r q) = sq3 (p-q) := by
  simp only [sq2,sq3,dot2,dot3,project,Prod.fst_sub,Prod.snd_sub]
  unfold Form.atPt at hp hq
  linear_combination
    (p.2.2 - q.2.2)^2 * h - 2*r*(p.2.2-q.2.2) * hp + 2*r*(p.2.2-q.2.2) * hq

variable {V F : Type} [Fintype V] [Fintype F] {face : F → V3 → Prop}
    {pos : V → V3} {uses : F → V → Prop} {adj : V → V → Prop}
    (m : PolyhedralSphere face pos uses adj)

include m

theorem flatten_hull (f : F) :
    ∃ g : V3 → V2, ∀ p q, Hull (face f) p → Hull (face f) q → sq2 (g p - g q) = sq3 (p-q) := by
  obtain ⟨l,h,other,hne⟩ := m.planar f
  obtain ⟨a,ha⟩ := m.occupied f
  have h₀ := h (pos a) (by rw [m.corners]; exact ⟨a,ha,rfl⟩)
  have hn : 0 < l.a^2 + l.b^2 + l.c^2 := by
    by_contra! e
    have za : l.a = 0 := by nlinarith [sq_nonneg l.b, sq_nonneg l.c]
    have zb : l.b = 0 := by nlinarith [sq_nonneg l.a, sq_nonneg l.c]
    have zc : l.c = 0 := by nlinarith [sq_nonneg l.a, sq_nonneg l.b]
    simp [Form.atPt,za,zb,zc] at h₀ hne
    exact hne h₀
  obtain ⟨r,hr⟩ := coefficient _ _ _ hn
  have vanishes (x : V3) (hx : Hull (face f) x) : l.atPt x = 0 := by
    induction hx with
    | vertex hv => exact h _ hv
    | between u a b _ _ hy hz => rw [affine,hy,hz]; ring
  exact ⟨project l r,fun p q hp hq => isometry l r hr p q (vanishes p hp) (vanishes q hq)⟩

end Flare.PolyhedralSphere
