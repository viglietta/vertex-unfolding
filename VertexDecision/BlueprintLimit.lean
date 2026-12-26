import VertexDecision.RimBank

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Separation Filter _root_.Topology

variable {I : Type} {F : Filter I} {x y z : I → V3} {a b c : V3}
variable {r h : I → ℝ} {s u : ℝ}

theorem mix_limit (p : Tendsto x F (𝓝 a)) (q : Tendsto y F (𝓝 b)) (t : Tendsto r F (𝓝 s)) :
    Tendsto (fun i => mix (x i) (y i) (r i)) F (𝓝 (mix a b s)) :=
  ((t.const_sub 1).smul p).add (t.smul q)

theorem Pattern.apex_limit (W : Pattern)
    (p : Tendsto x F (𝓝 a)) (q : Tendsto y F (𝓝 b)) (t : Tendsto z F (𝓝 c))
    (w : Tendsto r F (𝓝 s)) :
    Tendsto (fun i => W.apex (x i) (y i) (z i) (r i)) F (𝓝 (W.apex a b c s)) := by
  have k := mix_limit (mix_limit p q (tendsto_const_nhds (x := W.side.val))) t
    (tendsto_const_nhds (x := W.toward.val))
  exact k.fst_nhds.prodMk_nhds (k.snd_nhds.fst_nhds.prodMk_nhds w)

structure Converges (F : Filter I) (g : I → Blueprint) (f : Blueprint) : Prop where
  A : Tendsto (fun i => (g i).A) F (𝓝 f.A)
  B : Tendsto (fun i => (g i).B) F (𝓝 f.B)
  C : Tendsto (fun i => (g i).C) F (𝓝 f.C)
  D : Tendsto (fun i => (g i).D) F (𝓝 f.D)
  cuts : ∀ i, (g i).cuts = f.cuts
  mixed : ∀ i, (g i).mixed = f.mixed

namespace Converges

variable {g : I → Blueprint} {f : Blueprint}
variable (v : Converges F g f) (t : Tendsto r F (𝓝 s))
include v t

theorem raw (k : Knot) :
    Tendsto (fun i => (g i).raw (r i) k) F (𝓝 (f.raw s k)) := by
  have u : Tendsto (fun i => (g i).U) F (𝓝 f.U) := by
    simp only [Blueprint.U,v.cuts]; exact mix_limit v.D v.A tendsto_const_nhds
  have b : Tendsto (fun i => (g i).V) F (𝓝 f.V) := by
    simp only [Blueprint.V,v.cuts]; exact mix_limit v.D v.B tendsto_const_nhds
  have w : Tendsto (fun i => (g i).W (r i)) F (𝓝 (f.W s)) := by
    simp only [Blueprint.W,Blueprint.wDepth,v.cuts,v.mixed]
    apply mix_limit v.D v.C
    by_cases e : f.mixed = true
    · simpa only [ite_eq_left e] using t
    simp only [ite_eq_right e];exact tendsto_const_nhds
  rcases k with j|j
  · rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
    · exact v.A
    · exact v.B
    exact v.C
  rcases (by decide : ∀ k : Row, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4) j with rfl|rfl|rfl|rfl|rfl
  · simp only [Blueprint.raw,Blueprint.X,v.cuts];exact mix_limit w u tendsto_const_nhds
  · exact u
  · simp only [Blueprint.raw,Blueprint.Z,Blueprint.zDepth,v.cuts,v.mixed]
    apply mix_limit w v.C
    by_cases e : f.mixed = true
    · simpa only [ite_eq_left e] using t
    simp only [ite_eq_right e];exact tendsto_const_nhds
  · exact b
  · simp only [Blueprint.raw,Blueprint.Y,v.cuts];exact mix_limit w b tendsto_const_nhds

theorem tip (dep : Tendsto h F (𝓝 u)) (rates : Rates) (k : Socket) :
    Tendsto (fun i => (g i).tip rates (h i) (r i) k) F (𝓝 (f.tip rates u s k)) := by
  rcases k with j|⟨m,j⟩
  · exact v.raw t _
  apply mix_limit (v.raw t (.inr m)) (v.raw t (ray m j))
  apply Tendsto.mul _ dep
  simp only [Blueprint.clipRate,v.mixed]
  by_cases e : f.mixed = true ∧ m = 2 ∧ j = 0
  · simpa only [ite_eq_left e] using t
  simp only [ite_eq_right e];exact tendsto_const_nhds

end Converges

end VertexDecision.Cap.Patch
