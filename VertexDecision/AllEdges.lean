import VertexDecision.OrientChoice

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice Filter _root_.Topology
open VertexDecision.Transverse
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] (D : A.Parameters)
variable (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
variable {j : A.Tile} {sel : Nonroot j → Fin 3}

variable {D X pos} {S : A.Design sel} {δ : ℝ → ℝ} {w : U → ℝ} {ε h ν depth d r : ℝ}

variable {x : A.Tile → V2} {η : ℝ}

def AllEdges (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (S : A.Design sel) (h ν depth d r η : ℝ) :=
  ∀ τ c, Parallel (D.shapeAt X pos δ S h ν depth d r τ c) η

theorem AllEdges.persist {I : Type} {F : Filter I} {h' ν' depth' d' r' : I → ℝ}
    (k : D.AllEdges X pos δ S h ν depth d r η)
    (v : D.Variation X pos δ F h' ν' depth' d' r' h ν depth d r) :
    ∀ᶠ i in F, D.AllEdges X pos δ S (h' i) (ν' i) (depth' i) (d' i) (r' i) η := by
  refine eventually_all.mpr fun τ => eventually_all.mpr fun c => ?_
  exact (k τ c).persist (fun i => (v.design S τ c).tip v.curve v.cut _ i)

theorem Built.edges (g : D.Built X pos δ w ε)
    (k : D.AllEdges X pos δ S h ν 0 0 0 η) :
    ∀ᶠ depth : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0,
      D.AllEdges X pos δ S h ν depth d r η := by
  have le : 𝓝[>] (0:ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have a := k.persist (variation_fixed D X pos δ 0 tendsto_const_nhds tendsto_const_nhds
    from_right tendsto_const_nhds)
  filter_upwards [a] with depth m
  have b : D.Variation X pos δ (𝓝 0) (fun _ => h) (fun _ => ν)
      (fun _ => depth) id (fun _ => 0) h ν depth 0 0 :=
    ⟨g.continuous,g.continuous_slot h 0,g.family.varies,tendsto_const_nhds,
      tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds⟩
  filter_upwards [(m.persist b).filter_mono le] with d t
  exact t.persist (variation_fixed D X pos δ d tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds from_right)

end VertexDecision.Cap.Pins.Parameters
