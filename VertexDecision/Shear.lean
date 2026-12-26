import VertexDecision.Tilt
import VertexDecision.Scale

noncomputable section
namespace VertexDecision.Tilt
open Flare Filter Topology
open scoped Classical

theorem continuous_plan (n p : V2) : Continuous (fun d : ℝ => plan d n p) := by
  have h : ∀ d : ℝ, 1+d^2 ≠ 0 := fun _ => by positivity
  have k : ∀ d : ℝ, denom d n ≠ 0 := fun d => (den_pos d n).ne'
  have m : Continuous (fun d : ℝ => denom d n) := by unfold denom; fun_prop
  have w : Continuous (fun d : ℝ => ratio d n p) :=
    continuous_const.div m k
  unfold plan cosine scale
  fun_prop (disch := intro d; positivity)

variable {V E : Type} [Fintype E] (G : Cap.Links V E) (l r : E → V2) (n : V → V2)

theorem continuous_layout (v : V) (p : V2) :
    Continuous (fun d : ℝ => layout G l r n d v p) := by
  unfold layout Cap.Links.place Cap.Links.displacement
  apply (continuous_plan _ _).add
  apply continuous_finsetSum
  intro i _
  by_cases h : G.side i v
  · simp only [ite_eq_left h]
    exact continuous_const
  · simp only [ite_eq_right h]
    exact (continuous_plan _ _).sub (continuous_plan _ _)

def onPaper (d : ℝ) (v : V) (p : V2) := project (layout G l r n d v p)

theorem onPaper_start (v : V) (p q : V2) :
    onPaper G l r n 0 v p - onPaper G l r n 0 v q = shear (n v) (p-q) := by
  change project (G.place l r (fun u => plan 0 (n u)) v p -
    G.place l r (fun u => plan 0 (n u)) v q) = _
  rw [G.differences,difference,start]
  rfl

theorem onPaper_pin (tree : G.Tree) (d : ℝ) (e : E) :
    onPaper G l r n d (G.left e) (l e) = onPaper G l r n d (G.right e) (r e) := by
  unfold onPaper layout
  rw [G.joints _ _ _ tree]

theorem onPaper_continuous : Continuous (onPaper G l r n) := by
  apply continuous_pi
  intro v
  apply continuous_pi
  intro p
  have a := continuous_layout G l r n v p
  exact a.fst.prodMk a.snd.fst

theorem actual_projection (d : ℝ) (v : V) (p : V2) :
    project (spatial G l r n d v p) =
      Cell.flatten (scale d) (onPaper G l r n d v p) := rfl

theorem strict_tests {I : Type} [Finite I]
    (test : I → (V → V2 → V2) → ℝ)
    (hc : ∀ i, ContinuousAt (test i) (onPaper G l r n 0))
    (good : ∀ i, 0 < test i (onPaper G l r n 0)) :
    ∃ b : ℝ, 0 < b ∧ ∀ d : ℝ, 0 < d → d < b →
      ∀ i, 0 < test i (onPaper G l r n d) := by
  have all : ∀ᶠ d in 𝓝 (0:ℝ), ∀ i, 0 < test i (onPaper G l r n d) := by
    apply eventually_all.mpr
    intro i
    have c := (hc i).comp (x := 0) (onPaper_continuous G l r n).continuousAt
    exact c.eventually (lt_mem_nhds (good i))
  obtain ⟨b,hb,h⟩ := Metric.eventually_nhds_iff.mp all
  exact ⟨b,hb,fun d hd small => h (by rwa [Real.dist_eq,sub_zero,abs_of_pos hd])⟩

end VertexDecision.Tilt
