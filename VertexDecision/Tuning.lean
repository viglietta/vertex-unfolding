import VertexDecision.WallStart
import VertexDecision.DeckInstall
import VertexDecision.ScreenInstall
import VertexDecision.FoldedChoice
import VertexDecision.UpperOverlay

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare WallLine Outline Patch Filter _root_.Topology Separation Transverse
open scoped Classical
open Plates DiskSection
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1100000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    {D : A.Parameters} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
    {δ : ℝ → ℝ} {w : U → ℝ} {B L M ε ρ t h ν depth d r : ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}
    {G : Links A.Tile (Nonroot j)} {τ : A.Lift sel} {C : Cladding A.WallIndex sel}
local notation "Markers" => UnitDisk A.WallIndex sel
local notation "Joint" => SurfaceE A.WallIndex sel
local notation "V" => D.platform X pos δ S h ν d r
local notation "Floor" => joined S.order (pos d) V C
local notation "RimAt" => rimPos sel (assign (pos d) V C)
local notation "Cut" => splitEdge A.plates.special sel

structure Tuned (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (w : U → ℝ) {j : A.Tile} (sel : Nonroot j → Fin 3) (B L M t ε ρ : ℝ) : Prop where
  built : D.Built X pos δ w ε
  bend : A.Folded (X 0) (pos 0) D.H (D.low X pos 0)
  high : (pos 0 (A.point A.root)).2.2 + 4*(B+1) < D.H
  bounded : Range A (X 0) (pos 0) D.H L
  slack : A.slack (X 0) w ρ
  leρ : ε ≤ ρ
  small : ε ≤ 1/16
  tilt : 32*ε ≤ DiskArms.tilt M
  big : 10000 ≤ M
  scalar : M ∈ rationals
  height : t ∈ rationals
  gap : 3*DiskArms.theta M*Shell.range U (SurfaceE A.WallIndex sel) (4*L) ≤ 6*ρ
  far : 2*M*Shell.range U (SurfaceE A.WallIndex sel) (4*L) ≤ t
  long : 8*(B+4*L) ≤ t

theorem tune (f : A.UprightFamily X pos δ w) (sel : Nonroot j → Fin 3) (B : ℝ) :
    ∃ (D : A.Parameters) (L M t ε ρ : ℝ), D.Tuned X pos δ w sel B L M t ε ρ := by
  obtain ⟨H,hh,_,u⟩ := f.build_folded ((pos 0 (A.point A.root)).2.2 + 4*(B+1))
  obtain ⟨L,b⟩ := range_exists (A := A) (X 0) (pos 0) H
  obtain ⟨ρ,p,_,s⟩ := Cell.choose_small rationals f.margin
  let R₀ := Shell.range U (SurfaceE A.WallIndex sel) (4*L)
  obtain ⟨n,q⟩ := exists_nat_gt (max 10000 (480*R₀/(6*ρ)))
  let M : ℝ := n
  have large : 10000 ≤ M := (le_max_left _ _).trans q.le
  have mp : 0 < M := by linarith
  have tiny : 3*DiskArms.theta M*R₀ ≤ 6*ρ := by
    have a : 480*R₀/(6*ρ) ≤ M := (le_max_right _ _).trans q.le
    rw [div_le_iff₀ (by positivity)] at a
    rw [DiskArms.theta,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ mp]
    linarith
  obtain ⟨m,r⟩ := exists_nat_gt (max (8*(B+4*L)) (2*M*R₀))
  have tilt : 0 < DiskArms.tilt M := by unfold DiskArms.tilt; positivity
  have e : ∀ᶠ ε : ℝ in 𝓝 0, ε < ρ ∧ ε < 1/16 ∧ ε < DiskArms.tilt M/32 :=
    (gt_mem_nhds p).and ((gt_mem_nhds (by norm_num)).and (gt_mem_nhds (by positivity)))
  obtain ⟨ε,⟨D,rfl,good,bend⟩,a,c,v⟩ := (u.and (e.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨D,L,M,m,ε,ρ,good,bend,hh,b,s,a.le,c.le,by linarith,large,
    natCast_mem _ n,natCast_mem _ m,tiny,(le_max_right _ _).trans r.le,(le_max_left _ _).trans r.le⟩

end VertexDecision.Cap.Pins.Parameters
