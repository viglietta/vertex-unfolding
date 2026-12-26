import VertexDecision.UniformClip
import VertexDecision.DiskKit

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Plane Separation DiskSection Branches
open scoped Classical

structure Isometric (S : V3 → Prop) (g : V3 → V2) : Prop where
  dist : ∀ p q, S p → S q → sq2 (g p - g q) = sq3 (p-q)
  forms : ∀ l : Form, ∃ n : V2, ∃ e, ∀ p, S p → l.atPt p = e - dot2 n (g p)

namespace Isometric
variable {S : V3 → Prop} {g : V3 → V2}

private theorem chart_factor (a b c : ℝ) (h : 0 < a^2 + b^2 + c^2) :
    ∃ r : ℝ, r^2 * (a^2 + b^2) + 2*r*c = 1 ∧ c+r*(a^2 + b^2) ≠ 0 := by
  let t := Real.sqrt (a^2 + b^2 + c^2)
  have ht : 0 < t := Real.sqrt_pos.mpr h
  have tt : t^2 = a^2 + b^2 + c^2 := Real.sq_sqrt h.le
  have root : ∃ k : ℝ, k ≠ 0 ∧ k^2 - 2*k*c = a^2 + b^2 := by
    by_cases h₀ : 0 ≤ c
    · exact ⟨c+t,(add_pos_of_nonneg_of_pos h₀ ht).ne',by linear_combination tt⟩
    · exact ⟨c-t,by linarith,by linear_combination tt⟩
  obtain ⟨k,hk,eq⟩ := root
  refine ⟨1/k,?_,?_⟩
  · field_simp
    linarith only [eq]
  intro e
  field_simp at e
  have e1 : k = c := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (by linarith only [eq,e] : k*(k-c) = 0)).resolve_left hk
  rw [e1] at eq
  linarith only [h,eq]

theorem exists_of_flat (flat : FlatFace {x | S x}) {a : V3} (m : S a) :
    ∃ g, Isometric S g := by
  obtain ⟨l,f,x,u⟩ := flat
  have h₀ := f a m
  have hn : 0 < l.a^2 + l.b^2 + l.c^2 := by
    by_contra! e
    have za : l.a = 0 := by nlinarith [sq_nonneg l.b, sq_nonneg l.c]
    have zb : l.b = 0 := by nlinarith [sq_nonneg l.a, sq_nonneg l.c]
    have zc : l.c = 0 := by nlinarith [sq_nonneg l.a, sq_nonneg l.b]
    simp [Form.atPt,za,zb,zc] at h₀ u
    exact u h₀
  obtain ⟨r,hr,nz⟩ := chart_factor _ _ _ hn
  let g (p : V3) := (p.1-r*l.a*p.2.2,p.2.1-r*l.b*p.2.2)
  refine ⟨g,?_,?_⟩
  · intro p q hp hq
    have ha := f p hp
    have hb := f q hq
    simp only [sq2,sq3,dot2,dot3,g,Prod.fst_sub,Prod.snd_sub]
    unfold Form.atPt at ha hb
    linear_combination
      (p.2.2 - q.2.2)^2 * hr - 2*r*(p.2.2-q.2.2) * ha + 2*r*(p.2.2-q.2.2) * hb
  intro v
  let k := (v.c + r*(v.a*l.a+v.b*l.b))/(l.c+r*(l.a^2+l.b^2))
  have e : k * (l.c+r*(l.a^2+l.b^2)) = v.c+r*(v.a*l.a+v.b*l.b) := div_mul_cancel₀ _ nz
  refine ⟨(k*l.a-v.a,k*l.b-v.b),v.d-k*l.d,?_⟩
  intro p hp
  have ha := f p hp
  simp only [Form.atPt,dot2,g] at ha ⊢
  linear_combination k*ha - p.2.2*e

theorem inj (c : Isometric S g) {a b : V3} (ha : S a) (hb : S b) (e : g a = g b) : a = b := by
  have q := c.dist _ _ ha hb
  rw [e,sub_self] at q
  simp only [sq2,sq3,dot2,dot3,Prod.fst_zero,Prod.snd_zero,zero_mul,zero_add,Prod.fst_sub,
    Prod.snd_sub] at q
  ext
  all_goals nlinarith [sq_nonneg (a.1-b.1),sq_nonneg (a.2.1-b.2.1),sq_nonneg (a.2.2-b.2.2)]

theorem dots (c : Isometric S g) {a b u v : V3} (ha : S a) (hb : S b) (hu : S u) (hv : S v) :
    dot2 (g b - g a) (g v - g u) = dot3 (b-a) (v-u) := by
  have p := c.dist _ _ hb hu
  have q := c.dist _ _ ha hv
  have w := c.dist _ _ ha hu
  have y := c.dist _ _ hb hv
  simp only [sq2,sq3,dot2,dot3,Prod.fst_sub,Prod.snd_sub] at *
  linear_combination (p+q-w-y)/2

end Isometric

end VertexDecision.Cap.Patch
