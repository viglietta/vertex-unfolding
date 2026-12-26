import VertexDecision.PatchTile
import VertexDecision.RimLimit

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections Separation Filter DiskSection _root_.Topology

variable {M q : ℝ} {u : Fin 3 → V3} {g : V2}

theorem gradients (r : Ready M q u g) (l : Form) (onRim : ∀ i, l.atPt (u i) = 0) :
    l.a = -g.1*l.c ∧ l.b = -g.2*l.c := by
  have eq (i : Fin 3) : (l.a+g.1*l.c)*((u i).1-(u 0).1) +
      (l.b+g.2*l.c)*((u i).2.1-(u 0).2.1) = 0 := by
    have a := onRim i
    have b := onRim 0
    unfold Form.atPt at a b
    linear_combination a - b - l.c * r.rise 0 i
  have area := r.area
  constructor
  · apply mul_left_cancel₀ area
    unfold orient
    linear_combination ((u 2).2.1-(u 0).2.1) * eq 1 - ((u 1).2.1-(u 0).2.1) * eq 2
  · apply mul_left_cancel₀ area
    unfold orient
    linear_combination ((u 1).1-(u 0).1) * eq 2 - ((u 2).1-(u 0).1) * eq 1

theorem tilt_small (mp : 0 < M) (qp : 1 ≤ q) (r : Ready M q u g)
    (l b : Form) (down : l.c < 0) (zero : ∀ i, l.atPt (u i) = 0) :
    ∃ t : ℝ, 0 < t ∧ (Chart.combineForm l b (-t) 0).c < 0 ∧
      Shallow M (ratio (Chart.combineForm l b (-t) 0) (Chart.combineForm l b (-t) 0).c) := by
  have bound (x : ℝ) (a : 1000*M*q*|x| ≤ 1) : 40*M*|x| < 1 := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left qp (by positivity : 0 ≤ 1000*M)) (abs_nonneg x)
    linarith
  have ne : l.c-0*b.c ≠ 0 := by simpa using down.ne
  have small (x y w : ℝ) (e : x = -w*l.c) (a : 1000*M*q*|w| ≤ 1) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, 40*M*|(x-t*y)/(l.c-t*b.c)| < 1 := by
    have cont : ContinuousAt (fun t => 40*M*|(x-t*y)/(l.c-t*b.c)|) 0 := by fun_prop (disch := exact ne)
    have start : 40*M*|(x-0*y)/(l.c-0*b.c)| < 1 := by
      rw [e,zero_mul,zero_mul,sub_zero,sub_zero,mul_div_cancel_right₀ _ down.ne,abs_neg]
      exact bound w a
    exact (cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds start)
  have c : ContinuousAt (fun t : ℝ => l.c-t*b.c) 0 := by fun_prop
  have n : ∀ᶠ t : ℝ in 𝓝[>] 0, l.c-t*b.c < 0 :=
    (c.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using down))
  obtain ⟨x,y⟩ := gradients r l zero
  obtain ⟨t,tp,d,h,k⟩ := (eventually_mem_nhdsWithin.and
    (n.and ((small _ b.a _ x r.shear.x).and (small _ b.b _ y r.shear.y)))).exists
  refine ⟨t,tp,?_,?_,?_,?_⟩
  · simpa [Chart.combineForm,sub_eq_add_neg] using d
  · simp [ratio,Chart.combineForm,← sub_eq_add_neg,div_self d.ne]
  · simpa [ratio,Chart.combineForm,sub_eq_add_neg] using h.le
  · simpa [ratio,Chart.combineForm,sub_eq_add_neg] using k.le

end VertexDecision.Cap.Patch
