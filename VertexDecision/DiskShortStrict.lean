import VertexDecision.DiskShortStrictExact
import VertexDecision.DiskShortCycle
import VertexDecision.ContactOptionsSphere

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile
open Flare StrictTree DiskStrict Branches

variable {c : Profile} {t : ℝ} {W : V3} {o i : Index} {z : V2}

open Flare.Sections (Form)

private theorem form_add (l : Form) (x y : V3) {a b : ℝ} (e : a+b = 1) :
    l.atPt (a • x + b • y) = a * l.atPt x + b * l.atPt y := by
  simp [Form.atPt]
  linear_combination -l.d * e

theorem extreme_of_sides {F V : Type} {p : V → V3} {u : F → V → Prop}
    {z : F → V → V2} {adj : V → V → Prop}
    (simple : ∀ x, ¬adj x x)
    (sides : ∀ v i, u i v → ExactlyTwo (fun w => adj v w ∧ u i w))
    (support : ∀ i a b, adj a b → u i a → u i b → ∃ l : Form,
      l.atPt (p a) = 0 ∧ l.atPt (p b) = 0 ∧ ∀ x, u i x → x ≠ a → x ≠ b → 0 < l.atPt (p x))
    (h : StrictTree.Metric p u z) : StrictTree.Extreme u z := by
  intro i v hv
  obtain ⟨a,b,ne,edges⟩ := sides v i hv
  obtain ⟨ea,ha⟩ := (edges a).mpr (.inl rfl)
  obtain ⟨eb,hb⟩ := (edges b).mpr (.inr rfl)
  obtain ⟨l,lv,la,lp⟩ := support i v a ea hv ha
  obtain ⟨r,rv,rb,rp⟩ := support i v b eb hv hb
  have diff : a ≠ v := by rintro rfl; exact simple _ ea
  refine ⟨⟨_,a,⟨ha,diff⟩,rfl⟩,?_⟩
  let H := {x : V3 | 0 < l.atPt x + r.atPt x}
  have sub : p '' {x | u i x ∧ x ≠ v} ⊆ H := by
    rintro _ ⟨c,⟨hc,cv⟩,rfl⟩
    change 0 < l.atPt (p c) + r.atPt (p c)
    by_cases ca : c = a
    · subst c
      rw [la,zero_add]
      exact rp a hc cv ne
    by_cases cb : c = b
    · subst c
      rw [rb,add_zero]
      exact lp b hc cv ca
    exact add_pos (lp _ hc cv ca) (rp _ hc cv cb)
  have conv : Convex ℝ H := by
    rintro x (hx : 0 < l.atPt x + r.atPt x) y (hy : 0 < l.atPt y + r.atPt y) s t hs ht e
    change 0 < l.atPt (s • x + t • y) + r.atPt (s • x + t • y)
    rw [form_add _ _ _ e,form_add _ _ _ e]
    rcases hs.eq_or_lt with zero|pos
    · rw [← zero,zero_add] at e
      rw [← zero,e,zero_mul,zero_mul,zero_add,zero_add,one_mul,one_mul]
      exact hy
    linarith only [mul_pos pos hx,mul_nonneg ht hy.le]
  intro hit
  have bad : 0 < l.atPt (p v) + r.atPt (p v) := convexHull_min sub conv (ContactOptions.lift_corner h hv hit)
  rw [lv,rv,add_zero] at bad
  exact bad.false

theorem Works.strict (h : c.Works t W) (tp : 0 < t) (o : Index) (z : V2) :
    ∃ s : c.Path t W o z, ∃ D, s.Placed D ∧ StrictTree.Metric (c.pos t W) (has c.g) D ∧
      StrictTree.Extreme (has c.g) D ∧ StrictTree.Exact (has c.g) D (Path.tree o) := by
  obtain ⟨s⟩ := h.paths o z
  obtain ⟨D,a,m,e⟩ := s.strict_layout
  exact ⟨s,D,a,m,extreme_of_sides (irreflexive c.g) (fun v i => (circuit c.g i).two v)
    (c.convex tp h.high) m,e⟩

theorem Works.opens (h : c.Works t W) (tp : 0 < t) :
    StrictTree.Opens (c.pos t W) (has c.g) := by
  obtain ⟨_,D,_,m,v,e⟩ := h.strict tp 0 0
  exact ⟨D,Path.tree 0,m,v,e⟩

end VertexDecision.DiskSection.ShortBand.Profile
