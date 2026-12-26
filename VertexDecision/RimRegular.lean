import VertexDecision.OldSpan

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

theorem Prepared.clear_posts (f : D.Prepared X pos S) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ s b p i,
      (D.centers X pos S ν 0 s).1 ≠ (D.refSlot S h ν X pos b p i).1 := by
  have y : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s b p i,
      (D.centers X pos S 0 0 s).1 ≠ (D.refSlot S h 0 X pos b p i).1 := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun b => eventually_all.mpr fun p =>
      eventually_all.mpr fun i => ?_
    apply keep_gap tendsto_const_nhds (refSlot_limit D X pos S from_right tendsto_const_nhds b p i)
    rw [refSlot_base]
    simpa [Parameters.centers,mini,minusCopy] using (f.centers.gap s.2 (shaft A b p))
  filter_upwards [y] with h z
  refine eventually_all.mpr fun s => eventually_all.mpr fun b => eventually_all.mpr fun p =>
    eventually_all.mpr fun i => ?_
  have u : Continuous (fun ν => (D.centers X pos S ν 0 s).1) := by
    unfold Parameters.centers mini minusCopy
    fun_prop
  exact keep_gap (u.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (refSlot_limit D X pos S tendsto_const_nhds from_right b p i) (z s b p i)

theorem Prepared.old_clear (f : D.Prepared X pos S) (g : D.Built X pos δ w ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, D.DistinctOld S h ν X pos := by
  filter_upwards [f.clear_posts,g.generic (fun v => (D.low X pos 0 v).1)] with h k a
  have slot : ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ b p,
      Function.Injective (fun i => (D.refSlot S h ν X pos b p i).1) := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun p => refSlot_inj ?_ S
    exact a.1.ne (a₁ := (b,p,false)) (a₂ := (b,p,true)) (by simp)
  filter_upwards [k,g.hub_unique f,slot] with ν e c d
  exact ⟨d,c.1,c.2,e,a.1,a.2.1⟩

theorem DistinctOld.spans (a : D.DistinctOld S h ν X pos)
    (c : D.DistinctMark S h ν X pos) (f : D.Prepared X pos S) (dp : depth ≠ 0) :
    Spans (D.reference X pos S h ν depth 0) := by
  rintro (o|⟨m,k⟩)
  · have v (i) : D.reference X pos S h ν depth 0 (.inl o) i = highAt (D.centers X pos S ν 0)
        (D.lifted X pos h 0 0) (D.dips X pos S h ν 0 0) (i,o) :=
      D.peakRef X pos S h ν 0 (.inr (i,o))
    simp only [v]
    rcases o with (t|p)|p
    · exact fun i j e => congrArg Prod.fst (a.hubs (a₁ := (i,t)) (a₂ := (j,t)) e)
    · exact a.slots false p
    exact a.slots true p
  exact Blueprint.uniform_span _ _ (f.equal k) m dp (c.marks k) (c.separate k)

theorem Built.regular (g : D.Built X pos δ w ε) (f : D.Prepared X pos S) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ depth : ℝ, 0 < depth →
    Spans (D.reference X pos S h ν depth 0) ∧ Triangles (D.reference X pos S h ν depth 0) := by
  filter_upwards [f.old_clear g,f.mark_clear,f.small_rim g] with h o m t
  filter_upwards [o,m,t] with ν a b c depth p
  exact ⟨a.spans b f p.ne',c.triangles g f p.ne'⟩


end VertexDecision.Cap.Pins.Parameters
