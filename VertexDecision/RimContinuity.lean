import VertexDecision.RimLimits

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3} {δ : ℝ → ℝ}
variable {j : A.Tile} {sel : Nonroot j → Fin 3} (S : A.Design sel)
variable {w : U → ℝ} {ε : ℝ}

variable {I : Type} {F : Filter I} {h' r' d' ν' depth' : I → ℝ} {h r d ν depth : ℝ}

theorem Variation.reference
    (G : D.Variation X pos (fun _ => 1) F h' ν' depth' d' (fun _ => 0) h ν depth d 0)
    (e : A.Bank sel) (a : Fin 3) :
    Tendsto (fun i => D.reference X pos S (h' i) (ν' i) (depth' i) (d' i) e a) F
      (𝓝 (D.reference X pos S h ν depth d e a)) := by
  have u := G.rim S originLift e a
  exact u.fst_nhds.prodMk_nhds u.snd_nhds.fst_nhds

omit [Fintype R] in
theorem variation_fixed (D : A.Parameters) (X : ℝ → A.Bottom → V2)
    (pos : ℝ → A.Bottom → V3) (δ : ℝ → ℝ) (d : ℝ)
    (a : Tendsto h' F (𝓝 h)) (b : Tendsto ν' F (𝓝 ν)) (c : Tendsto depth' F (𝓝 depth))
    (k : Tendsto r' F (𝓝 r)) :
    D.Variation X pos δ F h' ν' depth' (fun _ => d) r' h ν depth d r := by
  refine ⟨fun _ => tendsto_const_nhds,?_,tendsto_const_nhds,a,b,c,k⟩
  intro m p i
  let f (t : ℝ × ℝ) := D.lifted X pos t.1 t.2 d m p i
  have v : Continuous f := by
    cases m <;> cases i <;> simp only [f,lifted,mouthAt,WallLine.Frame.plan,slotPoint,tick,
      bend,bulge,ite_true,ite_false,Bool.false_eq_true] <;> fun_prop
  change Tendsto (f ∘ (fun i => (h' i,r' i))) F (𝓝 (f (h,r)))
  exact (v.continuousAt (x := (h,r))).tendsto.comp (a.prodMk_nhds k)

theorem reference_vary (D : A.Parameters) (X : ℝ → A.Bottom → V2)
    (pos : ℝ → A.Bottom → V3) (d : ℝ)
    (a : Tendsto h' F (𝓝 h)) (b : Tendsto ν' F (𝓝 ν)) (c : Tendsto depth' F (𝓝 depth))
    (e : A.Bank sel) (i : Fin 3) :
    Tendsto (fun t => D.reference X pos S (h' t) (ν' t) (depth' t) d e i) F
      (𝓝 (D.reference X pos S h ν depth d e i)) :=
  (variation_fixed D X pos (fun _ => 1) d a b c (tendsto_const_nhds (x := 0))).reference S e i

theorem realPoint_cont (D : A.Parameters) (X : ℝ → A.Bottom → V2)
    (pos : ℝ → A.Bottom → V3) (δ : ℝ → ℝ)
    (h ν depth d : ℝ) (τ : A.Lift sel) (e : A.Bank sel) (i : Fin 3) :
    Continuous (fun r => D.realPoint X pos δ S h ν depth d r τ e i) := by
  refine continuous_iff_continuousAt.mpr fun r => ?_
  exact (variation_fixed D X pos δ d (tendsto_const_nhds (x := h))
    (tendsto_const_nhds (x := ν)) (tendsto_const_nhds (x := depth))
    (show Tendsto id (𝓝 r) (𝓝 r) from tendsto_id)).rim S τ e i

theorem Built.reference_cont (g : D.Built X pos δ w ε)
    (h ν depth : ℝ) (e : A.Bank sel) (i : Fin 3) :
    ContinuousAt (fun d => D.reference X pos S h ν depth d e i) 0 := by
  have m : D.Variation X pos (fun _ => 1) (𝓝 0) (fun _ => h) (fun _ => ν)
      (fun _ => depth) id (fun _ => 0) h ν depth 0 0 :=
    ⟨g.continuous,g.continuous_slot h 0,tendsto_const_nhds,tendsto_const_nhds,
      tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds⟩
  exact m.reference S e i

end VertexDecision.Cap.Pins.Parameters
