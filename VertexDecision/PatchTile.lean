import VertexDecision.PatchCarrier

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Separation Filter _root_.Topology

theorem lens {a b c x : V2} {l : V2 → ℝ} (flat : Slice.Flat l)
    (inside : OpenTriangle a b c x) (ha : 0 ≤ l a) (hb : 0 ≤ l b) (hc : 0 ≤ l c)
    (strict : 0 < l a ∨ 0 < l b ∨ 0 < l c) :
    0 < l x := by
  obtain ⟨u,v,hu,hv,s,rfl⟩ := inside
  have hs : 0 < 1-v := by linarith
  let p := ((1-u-v)/(1-v)) • a + (u/(1-v)) • b
  have step : (1-u-v)/(1-v) + u/(1-v) = 1 := by
    have k := hs.ne'
    field_simp
    ring
  have pos : 0 < l a * (1-u-v) ∨ 0 < l b * u ∨ 0 < l c * v := by
    rcases strict with h|h|h
    · exact .inl (mul_pos h (by linarith))
    · exact .inr (.inl (mul_pos h hu))
    · exact .inr (.inr (mul_pos h hv))
  have e : a + u • (b-a) + v • (c-a) = (1-v) • p + v • c := by
    have k := hs.ne'
    ext <;> simp [p] <;> field_simp <;> ring
  rw [e,flat _ _ _ _ (by ring)]
  unfold p
  rw [flat _ _ _ _ step]
  have k : (1-v)*(((1-u-v)/(1-v))*l a + (u/(1-v))*l b) + v*l c =
      l a * (1-u-v) + l b*u + l c*v := by
    have k := hs.ne'
    field_simp
  rw [k]
  have non := mul_nonneg ha (show 0 ≤ 1-u-v by linarith)
  rcases pos with h|h|h <;> linarith only [h,non,mul_nonneg hb hu.le,mul_nonneg hc hv.le]

namespace Frame

def Internal (f : Frame) := xy f.D ∈ _root_.interior (convexHull ℝ ({xy f.A,xy f.B,xy f.C} : Set V2)) ∧
  ∀ l : Form, planar l → 0 ≤ l.atPt f.A → 0 ≤ l.atPt f.B → 0 ≤ l.atPt f.C →
  (0 < l.atPt f.A ∨ 0 < l.atPt f.B ∨ 0 < l.atPt f.C) → 0 < l.atPt f.D

variable {f : Frame} {t : Cuts} {r : Rates} {d : ℝ}

theorem internal_of_fan (h : Cell.Fan (xy f.D) (xy f.A) (xy f.B) (xy f.C)) :
    f.Internal := by
  refine ⟨h.interior,fun l p a b c e => ?_⟩
  have k := lens (lifted_flat l) h.inside
  simp only [lifted_xy p] at k
  exact k a b c e

theorem internal_swap (h : Cell.Fan (xy f.D) (xy f.B) (xy f.A) (xy f.C)) :
    f.Internal := by
  refine ⟨?_,fun l p a b c e => ?_⟩
  · rw [Set.insert_comm]
    exact h.interior
  have k := lens (lifted_flat l) h.inside
  simp only [lifted_xy p] at k
  exact k b a c (by tauto)

def Short (r : Rates) (d : ℝ) := ∀ m i, 0 < r m i*d ∧ r m i*d < 1

theorem within {S : Set V2} (cv : Convex ℝ S) (a : xy f.A ∈ S)
    (b : xy f.B ∈ S) (c : xy f.C ∈ S) (apex : xy f.D ∈ S)
    (short : Short r d) (i : Socket) : xy (f.tip t r d i) ∈ S := by
  have step {p q : V3} (u : Depth) (hp : xy p ∈ S) (hq : xy q ∈ S) :
      xy (mix p q u.val) ∈ S := cv hp hq u.rest.le u.lo.le (by ring)
  have raw (k : Knot) : xy (f.raw t k) ∈ S := by
    have u := step t.u apex a
    have v := step t.v apex b
    have w := step t.w apex c
    rcases k with j|j
    · rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) j with rfl|rfl|rfl
      · exact a
      · exact b
      · exact c
    rcases (by decide : ∀ i : Row, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with
      rfl|rfl|rfl|rfl|rfl
    · exact step t.x w u
    · exact u
    · exact step t.z w c
    · exact v
    · exact step t.y w v
  rcases i with j|⟨m,j⟩
  · exact raw (.inl j)
  exact step ⟨_,(short m j).1,(short m j).2⟩ (raw (.inr m)) (raw (ray m j))

theorem tip_positive {l : Form} (a : 0 ≤ l.atPt f.A)
    (b : 0 ≤ l.atPt f.B) (c : 0 ≤ l.atPt f.C) (apex : 0 < l.atPt f.D)
    (short : Short r d) (m : Row) (i : Fin 3) :
    0 < l.atPt (f.tip t r d (.inr (m,i))) := by
  have step {p q : V3} (u : Depth) (hp : 0 < l.atPt p) (hq : 0 ≤ l.atPt q) :
      0 < l.atPt (mix p q u.val) := by
    rw [mix_eval]
    exact add_pos_of_pos_of_nonneg (mul_pos u.rest hp) (mul_nonneg u.lo.le hq)
  have high (j : Row) : 0 < l.atPt (f.raw t (.inr j)) := by
    have u := step t.u apex a
    have v := step t.v apex b
    have w := step t.w apex c
    rcases (by decide : ∀ i : Row, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with
      rfl|rfl|rfl|rfl|rfl
    · exact step t.x w u.le
    · exact u
    · exact step t.z w c
    · exact v
    · exact step t.y w v.le
  have weak (k : Knot) : 0 ≤ l.atPt (f.raw t k) := by
    rcases k with j|j
    · rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) j with rfl|rfl|rfl
      · exact a
      · exact b
      · exact c
    exact (high j).le
  exact step ⟨_,(short m i).1,(short m i).2⟩ (high m) (weak (ray m i))

theorem tile {I : Type} {v : I → V3} {a b c : I}
    (fa : f.A = v a) (fb : f.B = v b) (fc : f.C = v c)
    (tri : Cell.turn (flatPlan v a) (flatPlan v b) (flatPlan v c) ≠ 0)
    (central : f.Internal) (short : Short r d) (h : Certified (f.tip t r d)) (j : Row) :
    Tile v {a,b,c} (cells (f.tip t r d) j) := by
  have owner (i : Fin 3) : ∃ k ∈ ({a,b,c} : Set I), v k = f.tip t r d (.inl i) := by
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
    · exact ⟨a,by simp,fa.symm⟩
    · exact ⟨b,by simp,fb.symm⟩
    · exact ⟨c,by simp,fc.symm⟩
  refine ⟨⟨a,b,c,rfl,tri⟩,?_,?_,?_⟩
  · rintro _ ⟨i,_,rfl⟩
    have apex := interior_subset central.1
    simp only [Set.image_insert_eq,Set.image_singleton,flatPlan,← fa,← fb,← fc]
    exact within (convex_convexHull _ _) (subset_convexHull _ _ (by simp))
      (subset_convexHull _ _ (by simp)) (subset_convexHull _ _ (by simp)) apex short i
  · rintro l pl test strict _ ⟨i,_,rfl⟩
    rcases i with i|⟨m,i⟩
    · obtain ⟨k,e,q⟩ := owner i
      exact ⟨q ▸ test k e,fun _ => ⟨k,e,q⟩⟩
    have sa : 0 ≤ l.atPt f.A := by rw [fa]; exact test a (by simp)
    have sb : 0 ≤ l.atPt f.B := by rw [fb]; exact test b (by simp)
    have sc : 0 ≤ l.atPt f.C := by rw [fc]; exact test c (by simp)
    have sd := central.2 l pl sa sb sc (by
      rw [fa,fb,fc]
      simpa using strict)
    have positive := tip_positive (t := t) sa sb sc sd short m i
    exact ⟨positive.le,fun k => (positive.ne' k).elim⟩
  · obtain ⟨l,p⟩ := h.planes (label j)
    refine ⟨l,?_,?_⟩
    · rintro _ ⟨i,k,rfl⟩
      exact (p i).1 ((incidence _ _).mpr k)
    have ok (i : Fin 3) : 0 ≤ l.atPt (f.tip t r d (.inl i)) ∧
        (l.atPt (f.tip t r d (.inl i)) = 0 → cells (f.tip t r d) j (f.tip t r d (.inl i))) := by
      by_cases e : contains (label j) (.inl i)
      · exact ⟨((p _).1 e).ge,fun _ => ⟨_,(incidence _ _).mp e,rfl⟩⟩
      · exact ⟨((p _).2 e).le,fun k => (((p _).2 e).ne' k).elim⟩
    intro k hk
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk
    rcases hk with rfl|rfl|rfl
    · rw [← fa]; exact ok 0
    · rw [← fb]; exact ok 1
    · rw [← fc]; exact ok 2

theorem eventually_short (pos : ∀ m i, 0 < r m i) :
    ∀ᶠ d : ℝ in 𝓝 0, 0 < d → Short r d := by
  have short : ∀ᶠ d in 𝓝 (0:ℝ), ∀ m i, r m i*d < 1 := by
    refine eventually_all.mpr fun m => eventually_all.mpr fun i => ?_
    exact (show Continuous (fun d => r m i*d) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simp)
  exact short.mono fun _ h p m i => ⟨mul_pos (pos m i) p,h m i⟩

end Frame
end VertexDecision.Cap.Patch
