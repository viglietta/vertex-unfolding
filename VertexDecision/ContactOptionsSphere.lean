import VertexDecision.ContactOptionsUpper

noncomputable section
namespace VertexDecision.ContactOptions
open Flare Flare.Sections StrictTree

variable {F V : Type} {u : F → V → Prop} {z : F → V → V2} {p : V → V3}

private theorem preserve_dot (h : StrictTree.Metric p u z) {i : F} {v a b : V}
    (hv : u i v) (ha : u i a) (hb : u i b) :
    dot2 (z i a - z i v) (z i b - z i v) = dot3 (p a - p v) (p b - p v) := by
  have x := h i a v ha hv
  have y := h i b v hb hv
  have w := h i a b ha hb
  simp only [sq2,sq3,dot2,dot3,Prod.fst_sub,Prod.snd_sub] at x y w ⊢
  linear_combination (x + y - w) / 2

private def liftSet (p : V → V3) (u : F → V → Prop) (z : F → V → V2) (i : F) (v : V) :
    Set V2 :=
  {x | ∃ y ∈ convexHull ℝ (p '' {a | u i a ∧ a ≠ v}),
    ∀ a, u i a → dot2 (x-z i v) (z i a-z i v) = dot3 (y-p v) (p a-p v)}

private theorem affine_dot₂ (x y z r : V2) (a b : ℝ) (e : a + b = 1) :
    dot2 (a • x + b • y - z) r = a * dot2 (x-z) r + b * dot2 (y-z) r := by
  simp [dot2]
  linear_combination (z.1*r.1 + z.2*r.2) * e

private theorem affine_dot₃ (x y z r : V3) (a b : ℝ) (e : a + b = 1) :
    dot3 (a • x + b • y - z) r = a * dot3 (x-z) r + b * dot3 (y-z) r := by
  simp [dot3]
  linear_combination (z.1*r.1 + z.2.1*r.2.1 + z.2.2*r.2.2) * e

theorem lift_corner (h : StrictTree.Metric p u z) {i : F} {v : V} (hv : u i v)
    (hit : z i v ∈ convexHull ℝ (rest u z i v)) :
    p v ∈ convexHull ℝ (p '' {a | u i a ∧ a ≠ v}) := by
  have sub : rest u z i v ⊆ liftSet p u z i v := by
    rintro _ ⟨a,⟨ha,ne⟩,rfl⟩
    exact ⟨p a,subset_convexHull ℝ _ ⟨a,⟨ha,ne⟩,rfl⟩,fun b hb => preserve_dot h hv ha hb⟩
  have conv : Convex ℝ (liftSet p u z i v) := by
    rintro x ⟨y,hy,e⟩ x' ⟨y',hy',e'⟩ a b ha hb ab
    refine ⟨a • y + b • y',convex_convexHull ℝ _ hy hy' ha hb ab,?_⟩
    intro c hc
    rw [affine_dot₂ _ _ _ _ a b ab,affine_dot₃ _ _ _ _ a b ab,e c hc,e' c hc]
  obtain ⟨y,hy,eq⟩ := convexHull_min sub conv hit
  let H := {w : V3 | dot3 (w - p v) (y - p v) = 0}
  have right : p '' {a | u i a ∧ a ≠ v} ⊆ H := by
    rintro _ ⟨a,⟨ha,_⟩,rfl⟩
    change dot3 (p a - p v) (y - p v) = 0
    have o := eq a ha
    rw [sub_self] at o
    simp only [dot2,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero,dot3] at o ⊢
    linear_combination -o
  have good : Convex ℝ H := by
    rintro x (hx : dot3 (x - p v) (y - p v) = 0) x' (hx' : dot3 (x' - p v) (y - p v) = 0)
      a b _ _ ab
    change dot3 (a • x + b • x' - p v) (y - p v) = 0
    rw [affine_dot₃ _ _ _ _ a b ab,hx,hx',mul_zero,mul_zero,add_zero]
  have zero : dot3 (y-p v) (y-p v) = 0 := convexHull_min right good hy
  have e : y-p v = 0 := by
    generalize y-p v = w at zero ⊢
    unfold dot3 at zero
    have a := sq_nonneg w.1
    have b := sq_nonneg w.2.1
    have c := sq_nonneg w.2.2
    exact Prod.ext (show w.1 = 0 by nlinarith)
      (Prod.ext (show w.2.1 = 0 by nlinarith) (show w.2.2 = 0 by nlinarith))
  rwa [sub_eq_zero.mp e] at hy

private theorem form_add (l : Form) (x y : V3) {a b : ℝ} (e : a+b = 1) :
    l.atPt (a • x + b • y) = a * l.atPt x + b * l.atPt y := by
  simp [Form.atPt]
  linear_combination -l.d * e

variable [Fintype F] [Fintype V] {face : F → V3 → Prop} {adj : V → V → Prop}

theorem extreme_of_sphere (P : PolyhedralSphere face p u adj)
    (h : StrictTree.Metric p u z) : Extreme u z := by
  intro i v hv
  obtain ⟨a,b,ne,edges⟩ := P.twoSides v i hv
  obtain ⟨ea,ha⟩ := (edges a).mpr (.inl rfl)
  obtain ⟨eb,hb⟩ := (edges b).mpr (.inr rfl)
  obtain ⟨l,lv,la,lp⟩ := P.convex i v a ea hv ha
  obtain ⟨r,rv,rb,rp⟩ := P.convex i v b eb hv hb
  have diff : a ≠ v := by rintro rfl; exact P.simple _ ea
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
  have bad : 0 < l.atPt (p v) + r.atPt (p v) := convexHull_min sub conv (lift_corner h hv hit)
  rw [lv,rv,add_zero] at bad
  exact bad.false

theorem without_extreme (P : PolyhedralSphere face p u adj) (points tree : Bool)
    (more : (F → V → V2) → Prop) :
    Opens p u points tree more ↔ ∃ D : Development (FaceOn p u), D.connected ∧
      more (placed p u D) ∧ Rules points tree u (placed p u D) := by
  constructor
  · rintro ⟨D,c,_,e,h⟩
    exact ⟨D,c,e,h⟩
  rintro ⟨D,c,e,h⟩
  have m : StrictTree.Metric p u (placed p u D) := fun i a b ha hb =>
    D.rigid i _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  exact ⟨D,c,extreme_of_sphere P m,e,h⟩

end VertexDecision.ContactOptions
