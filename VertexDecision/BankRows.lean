import VertexDecision.BankSlots
import VertexDecision.RimContinuity

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare WallLine Outline Patch Filter _root_.Topology Separation Transverse
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}
variable {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}

def BySlot (a : A.Bank sel) := ∃ b p, a = bankSlot b p

def DistinctFocus (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (S : A.Design sel) := ∀ a b, a ≠ b →
    (D.focus X pos S a).1 ≠ (D.focus X pos S b).1 ∨ (BySlot a ∧ BySlot b)

private theorem right : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem Built.first_rows (g : D.Built X pos δ w ε) (focus : D.DistinctFocus X pos S)
    (same : ∀ a i, D.reference X pos S 0 0 0 0 a i = D.focus X pos S a) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      Sorted k (D.reference X pos S h 0 0 0) := by
  apply choose_direction (fun h => D.reference X pos S h 0 0 0)
  intro a b e
  rcases focus a b e with q|⟨⟨i,p,rfl⟩,⟨l,t,rfl⟩⟩
  · apply apart q
    all_goals
      intro i
      rw [← same _ i]
      exact reference_vary S D X pos 0 right tendsto_const_nhds tendsto_const_nhds _ _
  · exact g.slot_pair e

theorem Built.rows (g : D.Built X pos δ w ε) (focus : D.DistinctFocus X pos S)
    (same : ∀ a i, D.reference X pos S 0 0 0 0 a i = D.focus X pos S a) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0,
    ∀ᶠ depth : ℝ in 𝓝[>] 0, ∀ᶠ d : ℝ in 𝓝[>] 0,
      Sorted k (D.reference X pos S h ν depth d) := by
  filter_upwards [g.first_rows focus same] with k a
  filter_upwards [a] with h b
  have c : ∀ᶠ ν : ℝ in 𝓝[>] 0, Sorted k (D.reference X pos S h ν 0 0) :=
    b.keep _ (reference_vary S D X pos 0 tendsto_const_nhds right tendsto_const_nhds)
  filter_upwards [c] with ν z
  have x : ∀ᶠ depth : ℝ in 𝓝[>] 0, Sorted k (D.reference X pos S h ν depth 0) :=
    z.keep _ (reference_vary S D X pos 0 tendsto_const_nhds tendsto_const_nhds right)
  filter_upwards [x] with depth t
  exact t.keep _ (fun a i => (g.reference_cont S h ν depth a i).tendsto.mono_left nhdsWithin_le_nhds)

end VertexDecision.Cap.Pins.Parameters
