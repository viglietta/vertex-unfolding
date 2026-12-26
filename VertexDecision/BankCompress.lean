import VertexDecision.BankRows

noncomputable section
namespace VertexDecision.Transverse
open Flare Filter _root_.Topology Cap.Pins DiskSection
open scoped Classical

variable {E J : Type} {u : PerRim E} {k d H M : ℝ}

def compress (d H : ℝ) (u : PerRim E) (a : E) (i : Fin 3) := realize d H (u a i)

theorem Sorted.compress_rows (a : Sorted k u) (p : 0 < d) (H : ℝ) :
    RowOrder (tiltRows (d*k) (compress d H u)) := by
  have keep (x y : E) (b : Before k (u x) (u y)) :
      DiskSection.Before (tiltRows (d*k) (compress d H u)) x y := by
    intro i j
    have t := mul_lt_mul_of_pos_left (b i j) p
    simp only [level] at t
    simp only [tiltRows,compress,realize]
    linarith
  exact fun i j e => (a i j e).imp (keep i j) (keep j i)

def Triangles (u : PerRim E) := ∀ i, Cell.turn (u i 0) (u i 1) (u i 2) ≠ 0

def Spans (u : PerRim E) := ∀ i, Function.Injective (fun j => (u i j).1)

variable [Fintype E]
theorem compressed {μ : Filter J} (H k : ℝ) (m : 10000 ≤ M)
    (v : J → PerRim E) (δ : J → ℝ)
    (c : ∀ i j, Tendsto (fun x => v x i j) μ (𝓝 (u i j))) (g : Tendsto δ μ (𝓝 0))
    (sp : Spans u) :
    ∀ᶠ x in μ, 0 < δ x → Triangles (v x) → Sorted k (v x) →
      Reference M H (δ x*k) (compress (δ x) H (v x)) := by
  have angles : ∀ᶠ x in μ, 120*M*slots E*|δ x*k| ≤ 1 := by
    have t := (g.mul_const k).abs.const_mul (120*M*slots E)
    exact (t.eventually (gt_mem_nhds (by simp : 120*M*slots E*|(0:ℝ)*k| < 1))).mono
      fun _ h => le_of_lt h
  have t : ∀ᶠ x in μ, ∀ i j l, j ≠ l → 100*M*slots E*
      |δ x*(v x i l).2 - δ x*(v x i j).2| < |(v x i l).1-(v x i j).1| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
    by_cases e : j = l
    · exact Eventually.of_forall fun _ h => (h e).elim
    have z := ((g.mul (c i l).snd_nhds).sub (g.mul (c i j).snd_nhds)).abs.const_mul (100*M*slots E)
    have r := ((c i l).fst_nhds.sub (c i j).fst_nhds).abs
    have eq : (u i l).1 ≠ (u i j).1 := fun w => e ((sp i w).symm)
    exact (z.eventually_lt r (by simpa using abs_pos.mpr (sub_ne_zero.mpr eq))).mono fun _ h _ => h
  filter_upwards [angles,t] with x a f p tri row
  refine ⟨m,a,fun _ _ => rfl,fun i => ⟨?_,f i⟩,row.compress_rows p H⟩
  have z := Cell.turn_flatten (δ x) (v x i 0) (v x i 1) (v x i 2)
  exact ne_of_eq_of_ne z (mul_ne_zero p.ne' (tri i))

theorem Spans.keep {μ : Filter J} (s : Spans u) (v : J → PerRim E)
    (c : ∀ i j, Tendsto (fun x => v x i j) μ (𝓝 (u i j))) :
    ∀ᶠ x in μ, Spans (v x) := by
  simp only [Spans,Function.Injective]
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
  by_cases e : j = l
  · exact Eventually.of_forall fun _ _ => e
  have z : (u i j).1 ≠ (u i l).1 := fun h => e (s i h)
  have t := (c i j).fst_nhds.sub (c i l).fst_nhds
  exact (t.eventually_ne (sub_ne_zero.mpr z)).mono fun _ n h => (n (sub_eq_zero.mpr h)).elim

end VertexDecision.Transverse
