import VertexDecision.TrimPreserves
import VertexDecision.TrimFormulaSize
import VertexDecision.OrdinaryPolicyStrip

noncomputable section
namespace VertexDecision
open Flare Cap Cap.Outline Cap.Pins DiskSection Variants FrameRecover
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000

def Instance.selection (P : Instance) {U : Type} (e : U ↪ P.F) :=
  ∃ d : Development (fun i => FaceOn (ETR.spatial ∘ P.coord) P.uses (e i)), d.connected

def Instance.plated (P : Instance) (n : ℕ) :=
  P.valid ∧ (∀ f, Flags.mass (P.uses f) ≤ max n 8) ∧
    (∀ v, Flags.mass (P.adj v) ≤ 27) ∧ (∃ v, Flags.mass (P.adj v) = 27)

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    {A : Pins U K R} {w : U → ℝ} {δ : ℝ → ℝ} {X : ℝ → A.Bottom → V2}
    {p : ℝ → A.Bottom → V3} {C : R → V2} {n : ℕ}

theorem Cap.Pins.UprightFamily.selected_at (up : A.UprightFamily X p δ w)
    (metric : ∀ d, A.congruent C (p d))
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n) :
    ∃ (P : Instance) (e : U ↪ P.F), P.plated n ∧
      Fintype.card P.F + Fintype.card P.N + 6141 = 17601 * Fintype.card R ∧
      (P.selection e ↔ A.Paper C) ∧ P.preserves e := by
  obtain ⟨c,d,_,eq,_,_⟩ := up.strip_prepare 1
  have m : A.congruent C (outlineFloor c.p) := by rw [eq]; exact metric d
  obtain ⟨b,g,W,x,a,_,tall,_,h,pos,scale,sphere,sides,degree⟩ := c.integer27 n plates
  have real : 0 < (a:ℝ) := by exact_mod_cast pos
  let u := A.strip.trimUses A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g
  let j := A.strip.trimEdge A.sideLabel c.sel c.order b.sort A.stripBase A.tile_count g
  let P : Instance := ⟨_,_,inferInstance,inferInstance,x,u,j⟩
  let e : U ↪ P.F := ⟨c.originalFace,c.original_inj⟩
  have ans : P.selection e ↔ A.Paper C :=
    (StripCore.base_iff (g:=g) real scale sphere.distinct m).symm
  refine ⟨P,e,⟨sphere,sides,degree,A.trim_sharp A.sideLabel c.sel c.order b.sort g
    c.ready.hits sphere degree⟩,A.trim_total c.sel,ans,?_⟩
  exact StripCore.preserved h tall privateStart real scale

theorem Cap.Pins.UprightFamily.selected (up : A.UprightFamily X p δ w)
    (metric : ∀ d, A.congruent C (p d))
    (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n) :
    ∃ (P : Instance) (e : U ↪ P.F), P.plated n ∧
      Fintype.card P.F + Fintype.card P.N + 6141 = 17601 * Fintype.card R ∧
      (P.selection e ↔ A.Paper C) ∧ P.preserves e := by
  obtain ⟨x,l,r⟩ := A.free_side
  have y := up.change_root (A.along x) r
  obtain ⟨P,e,h,k,v,w⟩ := y.selected_at (C:=C) metric (A.unpinned x l r) plates
  refine ⟨P,e,h,k,v.trans ?_,w⟩
  exact ⟨fun ⟨z,m⟩ => ⟨z,m.rigid,m.apart,m.pin⟩,fun ⟨z,m⟩ => ⟨z,m.rigid,m.apart,m.pin⟩⟩

end
end VertexDecision
