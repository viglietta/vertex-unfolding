import VertexDecision.ScreenBase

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

theorem patch_compatible
    (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d)
    (u : A.Upright (X d) (pos d) (δ d) w)
    (s : ∀ j, Small (D.rate j) h 0)
    (o : O)
    (a : A.plan.Under A.plates.special sel Y Y0)
    (c0 : Cladding A.WallIndex sel) (f : SideSet)
    (m : Row) (c : Ordinary A.WallIndex sel) :
    Compatible (D.H+h) {x | Walls P f x} (Set.range (Mouth (.inr (m,c)))) ∨
    ∃ l, f = topIndex sel (.inr (l,c)) := by
  have hp := (s none).rise
  have own (y) (hy : y ∈ Set.range (Mouth (.inr (m,c)))) :
      Deep Y (marks (Roof c.val)) y := by
    obtain ⟨i,rfl⟩ := hy
    have z := a.mark c m i
    simp only [sheetAt,read_tag] at z
    exact z
  have cover : Patch.Cover Y (marks (Roof c.val)) (Set.range (Mouth (.inr (m,c)))) :=
    ⟨o.span _,fun y hy => (own _ hy).1,fun y hy => .inr (own _ hy).2⟩
  rcases core_cases A.plates.special sel f with ⟨i,rfl⟩|⟨j,rfl⟩|⟨z,rfl⟩
  · left
    rw [scaffold,A.plan.lower_plate]
    left
    intro x hx hy
    exfalso
    clear hy
    induction hx with
    | vertex e =>
      obtain ⟨⟨b,_,rfl⟩,e⟩ := e
      linarith [k.tall b]
    | between _ _ _ _ _ ih _ => exact ih
  · left
    rw [scaffold,A.plan.as_wall _ _ _ _ _ _ j a c0]
    apply (D.peak_attached X pos δ h 0 d _ _).new_compatible g k u s o
      (peak_test sel (g.rising k).1 s o) (platform_top hp) j c.val _ cover (fun y h => (own y h).2)
    rintro _ ⟨i,rfl⟩
    exact D.realPoint_high X pos δ S h ν depth d τ _ _
  by_cases same : source sel z = c.val
  · obtain ⟨l,rfl⟩ := source_cell sel (c := c) same
    exact .inr ⟨_,rfl⟩
  left
  rw [scaffold,A.plan.as_tile]
  left
  intro x hx hy
  have ne : ¬ marks (Roof c.val) ⊆ marks (Roof (source sel z)) :=
    fun h => same (A.plan.raw_inclusion A.plates.special (fun _ p => h p)).symm
  have t := (a.shell S.order z (o.span _)).1
  exact (cover.miss t ne (o.triangles _ _) (fun _ h => (own _ h).2) hy
    (Hull.mono (fun _ h => h.1) hx)).elim

end VertexDecision.Cap.Pins.Parameters
