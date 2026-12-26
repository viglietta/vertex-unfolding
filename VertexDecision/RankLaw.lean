import VertexDecision.SpacingLimit
import VertexDecision.TwinDivider

noncomputable section
namespace VertexDecision.DiskSection
open Flare Separation DiskArms Filter _root_.Topology
open scoped Classical

variable {D F J : Type} [Fintype D] {u : D → Fin 3 → V3} {r : D → ℝ} {M H θ : ℝ}
    {μ : Filter J}

def underRank (r : D → ℝ) (i : D) := Finset.univ.filter (fun j => r j+1 ≤ r i)

structure SortedBy (M : ℝ) (u : D → Fin 3 → V3) (r : D → ℝ) : Prop where
  index : ∀ d, r d = ((underRank r d).card:ℝ)+1
  unique : ∀ i j, i ≠ j → r i+1 ≤ r j ∨ r j+1 ≤ r i
  view : ∃ k, 120*M*slots D*|k| ≤ 1 ∧ ∀ d e, r d+1 ≤ r e →
    (divider k 0).atPt (u d 0) < (divider k 0).atPt (u e 0) ∧ ∀ a b,
      (divider k (barrier (slots D) (r d))).atPt (u d a) <
        (divider k (barrier (slots D) (r d))).atPt (u e b)

theorem Reference.by_angle (a : Reference M H θ u) (v : J → D → Fin 3 → V3)
    (c : ∀ i j, Tendsto (fun x => v x i j) μ (𝓝 (u i j))) :
    ∀ᶠ x in μ, SortedBy M (v x) (numbering θ u) := by
  let y := tiltRows θ u
  let i := numbering θ u
  have first : ∀ᶠ x in μ, ∀ d e, i d+1 ≤ i e →
      (divider θ 0).atPt (v x d 0) < (divider θ 0).atPt (v x e 0) := by
    refine eventually_all.mpr fun d => eventually_all.mpr fun e => ?_
    by_cases h : i d+1 ≤ i e
    · have order := a.sorted.sorted d e h 0 0
      have t (d) : Tendsto (fun x => (divider θ 0).atPt (v x d 0)) μ (𝓝 (y d 0).2.1) := by
        simp only [divider,Sections.Form.atPt,y,tiltRows,neg_zero,zero_mul,one_mul,add_zero]
        exact ((c d 0).fst_nhds.const_mul θ).add (c d 0).snd_nhds.fst_nhds
      exact ((t d).eventually_lt (t e) order).mono fun _ t _ => t
    exact Eventually.of_forall fun _ t => (h t).elim
  have last := a.sorted.retained (H:=H) a.high (fun x => tiltRows θ (v x)) (by
    intro i j
    have t := c i j
    exact Tendsto.prodMk_nhds t.fst_nhds (Tendsto.prodMk_nhds
      ((t.fst_nhds.const_mul θ).add t.snd_nhds.fst_nhds) t.snd_nhds.snd_nhds))
  filter_upwards [first,last] with x h l
  refine ⟨?_,a.sorted.ranked,θ,a.transverse,fun d e t => ⟨h _ _ t,fun b z => ?_⟩⟩
  · intro d
    have eq : underRank i d = predecessors y d := by
      ext e
      rw [underRank,predecessors,Finset.mem_filter,Finset.mem_filter]
      exact and_congr_right fun _ => ⟨a.sorted.sorted _ _,Before.lt⟩
    exact congrArg (fun t : Finset D => (t.card:ℝ)+1) eq.symm
  simpa only [driftPlane,divider,Sections.Form.atPt,tiltRows,numbering,
    zero_mul,one_mul,zero_add] using l d e t b z

end VertexDecision.DiskSection
