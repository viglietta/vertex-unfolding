import VertexDecision.ScreenSpacing
import VertexDecision.RimRegular
import VertexDecision.ZeroOverlay

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare WallLine Outline Patch Filter _root_.Topology Separation Transverse
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}
variable {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}
open DiskSection Plates
variable {ν depth M θ : ℝ} {τ : A.Lift sel} {C : Cladding A.WallIndex sel}
local notation "Node" => CoreV (Belt R) A.WallIndex A.Bottom sel
local notation "SideSet" => CoreF U A.WallIndex sel
local notation "Marker" => UnitDisk A.WallIndex sel
local notation "Y" => D.platform X pos δ S h ν d 0
local notation "P" => D.scaffold X pos δ S h ν depth d 0 τ
local notation "Y0" => D.sheetAt X pos δ S h ν depth d 0 τ
local notation "O" => A.plan.Overlay A.plates.special (D.low X pos d) (D.centers X pos S ν d)
  (D.lifted X pos h 0 d) (D.dips X pos S h ν d 0) (δ d) Y
variable [Fintype K] [Fintype U]
local notation "Uses" => A.plan.coreUses A.plates.special sel S.order A.foundation A.tile_count
local notation "Walls" => A.plan.coreFace A.plates.special sel S.order A.foundation A.tile_count
local notation "Room" => A.plan.CoreGeometry A.plates.special sel S.order A.foundation A.tile_count
local notation "Roof" => A.plan.roof A.plates.special
local notation "Mouth" => D.realPoint X pos δ S h ν depth d 0 τ
set_option maxHeartbeats 780000

omit [Fintype K] [Fintype U] in
theorem Built.stable_shape (g : D.Built X pos δ w ε)
    (z : Triangles (D.reference X pos S h ν depth 0)) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, Triangles (D.reference X pos S h ν depth d) := by
  refine eventually_all.mpr fun e => ?_
  let f (d) (i) := D.reference X pos S h ν depth d e i
  have t (i) : ContinuousAt (fun d => f d i) 0 := g.reference_cont S h ν depth e i
  have c : ContinuousAt (fun d => Cell.turn (f d 0) (f d 1) (f d 2)) 0 := by
    have u := t 0
    have v := t 1
    have w := t 2
    unfold Cell.turn Plane.det
    fun_prop
  exact (c.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne (z e)

def Mountable (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (S : A.Design sel) (M h ν depth d r : ℝ) :=
  ∀ τ : A.Lift sel, ∀ c0 : Cladding A.WallIndex sel,
    let v := D.platform X pos δ S h ν d r
    (∀ c m i, c0.loc c (.inr (m,i)) = D.realPoint X pos δ S h ν depth d r τ (.inr (m,c)) i) →
    A.plan.Decked A.plates.special sel S.order v c0 →
    (∀ c, (c0.frame c).Raised) →
    A.plan.CoreGeometry A.plates.special sel S.order A.foundation A.tile_count (assign (pos d) v c0) →
    ∃ rank : Marker → ℝ, (∀ e, rank e ∈ rationals) ∧
      (∀ e, SmallRat (Nat.card Marker+1) (rank e)) ∧
      Spacing M (slots Marker) (joined S.order (pos d) v c0)
        (rimPos sel (assign (pos d) v c0)) rank

theorem Built.mountable (g : D.Built X pos δ w ε) (f : D.Prepared X pos S)
    (big : 10000 ≤ M) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ᶠ depth : ℝ in 𝓝[>] 0,
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in 𝓝[>] 0, D.Mountable X pos δ S M h ν depth d r := by
  obtain ⟨k,q⟩ := (g.rows f.focus (D.reference_zero X pos S)).exists
  filter_upwards [q,g.regular f,g.zero_overlay f] with h t z o
  filter_upwards [t,z,o] with ν p y a
  have lt : ∀ᶠ depth : ℝ in 𝓝[>] 0, depth < 1 :=
    (gt_mem_nhds (show (0:ℝ) < 1 from one_pos) : ∀ᶠ d in 𝓝 (0:ℝ), d < 1).filter_mono nhdsWithin_le_nhds
  filter_upwards [p,lt,self_mem_nhdsWithin] with depth rows dl dp
  obtain ⟨sp,tri⟩ := y depth dp
  have short (c) : Patch.Frame.Short (S.patch c).rates depth := by
    intro m i
    rw [f.equal c]
    simpa using And.intro (show 0 < depth from dp) dl
  filter_upwards [rows,g.stable_shape tri,g.compressed_rows sp k big,g.keeps,g.family.valid,a]
    with d b c e l u ov
  apply eventually_all.mpr
  intro τ
  have p := scaffold_reference (e c b) τ
  exact screen_spacing g l u ov.2.1 ov.2.2 p (D.sheet_under X pos δ S h ν depth d τ short) rationals

end VertexDecision.Cap.Pins.Parameters
