import VertexDecision.BankCompress

noncomputable section
namespace VertexDecision.Cap
open Flare Patch Filter _root_.Topology Transverse DiskSection

theorem Patch.read_inj {T P L : Type} : Function.Injective (Patch.read (T := T) (P := P) (C := L)) := by
  let g : Old T P ⊕ Row × L → Disk T P L := Sum.elim Cap.along (fun u => Patch.tag u.1 u.2)
  have inv : Function.LeftInverse g Patch.read := by
    rintro ((a|(b|c|d))|(e|f)) <;> rfl
  exact inv.injective

end VertexDecision.Cap

namespace VertexDecision.Cap.Pins.Parameters
open Flare WallLine Outline Patch Filter _root_.Topology Separation Transverse
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}
variable {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}
open DiskSection
variable {ν depth k M : ℝ}

def array (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (S : A.Design sel) (h ν depth d : ℝ) : PerRim (UnitDisk A.WallIndex sel) :=
  D.reference X pos S h ν depth d ∘ Patch.read

theorem Built.compressed_rows (g : D.Built X pos δ w ε)
    (sp : Spans (D.reference X pos S h ν depth 0)) (k : ℝ) (big : 10000 ≤ M) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, Triangles (D.reference X pos S h ν depth d) →
      Sorted k (D.reference X pos S h ν depth d) →
      Reference M (D.H+h) (δ d*k)
        (Transverse.compress (δ d) (D.H+h) (D.array X pos S h ν depth d)) := by
  have lim : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
    simpa [g.family.limit] using (g.family.varies.tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  have t := Transverse.compressed (D.H+h) k big (u := D.array X pos S h ν depth 0)
    (D.array X pos S h ν depth) δ (fun i j =>
      (g.reference_cont S h ν depth (Patch.read i) j).tendsto.mono_left nhdsWithin_le_nhds)
    lim (fun i => sp (Patch.read i))
  filter_upwards [t,g.family.valid] with d a z tri y
  apply a z.positive (fun i => tri (Patch.read i))
  exact fun i j e => y (Patch.read i) (Patch.read j) (Patch.read_inj.ne e)

theorem mount {I : Type} (S : A.Design sel)
    (a : Reference M (D.H+h) (δ d*k)
        (Transverse.compress (δ d) (D.H+h) (D.array X pos S h ν depth d)))
    (zero : ∀ τ e i, D.realPoint X pos δ S h ν depth d 0 τ e i =
      realize (δ d) (D.H+h) (D.reference X pos S h ν depth d e i)) :
    let u := Transverse.compress (δ d) (D.H+h) (D.array X pos S h ν depth d)
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ τ, ∀ walls : I → V3 → Prop,
      let R := D.realPoint X pos δ S h ν depth d r τ ∘ Patch.read
      (∀ f i, Screen M {x | walls f x} (Set.range (R i))) →
      Spacing M (slots (UnitDisk A.WallIndex sel)) walls R (numbering (δ d*k) u) := by
  intro u
  refine eventually_all.mpr fun τ => a.spacing
    (fun r => D.realPoint X pos δ S h ν depth d r τ ∘ Patch.read) ?_
  intro i j
  have l := realPoint_cont S D X pos δ h ν depth d τ (Patch.read i) j
  have t := (l.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  rw [zero] at t
  exact t

end VertexDecision.Cap.Pins.Parameters
