import VertexDecision.TenEndAxis

noncomputable section
namespace VertexDecision.Ten.End
open Flare

variable {m : ℕ} [NeZero m] {g : Fin m → V2} {w : Fin m → ℝ} {d δ j t b : ℝ}

theorem pendant_first (a : Range d δ) (i : Fin 9) (ne : i ≠ 0) :
    (shape d δ triangle pendant 0).2 < (shape d δ triangle pendant i).2 := by
  have u : 0 < 1-τ δ := by linarith only [a.tiny]
  have p := mul_pos (mul_pos a.bend_pos a.positive) u
  have l := mul_le_mul_of_nonneg_right a.bend_hi a.positive.le
  have k := mul_le_of_le_one_right (mul_pos a.bend_pos a.positive).le
    (show 1-τ δ ≤ 1 by linarith only [a.positive])
  revert ne
  fin_cases i <;>
    norm_num [shape,expand,pendant,triangle,frac,bend,Fin.reduceFinMk] <;>
    linarith only [a.bend_hi,a.bend_pos,a.positive,p,l,k]

theorem pendant_spans (a : Range d δ) (i : Fin 9) :
    |(shape d δ triangle pendant i).2 - (shape d δ triangle pendant (i+1)).2| <
      pendantLimit δ i := by
  have l := pendant_length a i
  have h : 0 < pendantLimit δ i := by unfold pendantLimit; split; exact a.positive; norm_num
  let g := shape d δ triangle pendant
  have k := sq_nonneg ((g (i+1)).1-(g i).1)
  change |(g i).2-(g (i+1)).2| < _
  change sq2 (g (i+1)-g i) < _ at l
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at l
  by_contra! bad
  have e := sq_le_sq₀ h.le (abs_nonneg _) |>.mpr bad
  rw [sq_abs] at e
  linarith only [e,l,k]

structure Certified (g : Fin m → V2) (w : Fin m → ℝ) (first : Fin m) (b : ℝ) : Prop where
  strict : Strict g
  width : ExceedsWidth (body g) b
  axis : ∃ q : ℚ, 0 < q ∧ ∀ t : ℝ, 0 < t → t ≤ q →
    GoodAxis g w t ∧ ∀ i, i ≠ first → score (g first) t < score (g i) t

theorem Spans.certified (h : Spans g w) (s : Strict g) (wide : ExceedsWidth (body g) b) :
    Certified g w 2 b := ⟨s,wide,h.axis s⟩

theorem pendant_certified (a : Range d δ) :
    Certified (shape d δ triangle pendant) (pendantLimit δ) 0 (7/50) := by
  have s := (pointed_strict a).2.2.2.2.2
  obtain ⟨q,p,h⟩ := choose_axis s (pendant_spans a)
  exact ⟨s,pendant_width _ _,q,p,fun x l r => ⟨h x l r,
    fun i e => (h x l r).order 0 i (pendant_first a i e)⟩⟩

def comparisonPlate (d δ j t : ℝ) :=
  shape d δ (flat d (23/8+t+j/10) (23/8+t-j/10)) comparison

theorem comparison_certified (a : Range d δ) (slope : |j| ≤ 1) (small : |t| ≤ 2*δ^2) :
    Certified (comparisonPlate d δ j t) base 2 (36/25) := by
  obtain ⟨l,r⟩ := abs_le.mp slope
  obtain ⟨lo,hi⟩ := abs_le.mp small
  have sq : δ^2 ≤ 1/1000000 := by nlinarith only [a.top,a.low]
  have b₁ : 277/100 ≤ 23/8+t+j/10 := by linarith
  have b₂ : 23/8+t+j/10 ≤ 298/100 := by linarith
  have b₃ : 277/100 ≤ 23/8+t-j/10 := by linarith
  have b₄ : 23/8+t-j/10 ≤ 298/100 := by linarith
  exact (comparison_spans a b₁ b₂ b₃ b₄).certified (comparison_strict a b₁ b₂ b₃ b₄)
    (comparison_width a (by linarith))

theorem ends (a : Range d δ) (tiny : δ ≤ 1/10000000000) :
    (∀ j t, |j| ≤ 1 → |t| ≤ 2*δ^2 →
      Certified (comparisonPlate d δ j t) base 2 (36/25)) ∧
    Certified (shape d δ (tether d δ) pointed) (link δ) 2 (36/25) ∧
    Certified (shape d δ (upperR d) pointed) base 2 (36/25) ∧
    Certified (shape d δ (upperL d) pointed) base 2 (36/25) ∧
    Certified (shape d δ (fixedR d) lowerR) (bar 7) 2 (36/25) ∧
    Certified (shape d δ (fixedL d) lowerL) (bar 6) 2 (36/25) ∧
    Certified (shape d δ triangle pendant) (pendantLimit δ) 0 (7/50) := by
  obtain ⟨u,v,w,x,y,_⟩ := pointed_strict a
  obtain ⟨U,V,W,X,Y⟩ := pointed_width a
  exact ⟨fun _ _ => comparison_certified a,(tether_spans a).certified u U,
    (upperR_spans a).certified v V,(upperL_spans a).certified w W,
    (fixedR_spans a tiny).certified x X,(fixedL_spans a tiny).certified y Y,pendant_certified a⟩

end VertexDecision.Ten.End
