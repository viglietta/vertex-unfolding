import VertexDecision.RankCost
import VertexDecision.RankLaw
import VertexDecision.ScreenAll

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

theorem screen_spacing_rank
    (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d)
    (u : A.Upright (X d) (pos d) (δ d) w)
    (s : ∀ j, Small (D.rate j) h 0)
    (o : O) (p : Reference M (D.H+h) θ (rimPos sel P))
    (a : A.plan.Under A.plates.special sel Y Y0)
    (field : Subfield ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ c0 : Cladding A.WallIndex sel,
    let v := D.platform X pos δ S h ν d r
    (∀ c m i, c0.loc c (.inr (m,i)) = D.realPoint X pos δ S h ν depth d r τ (.inr (m,c)) i) →
    A.plan.Decked A.plates.special sel S.order v c0 →
    (∀ c, (c0.frame c).Raised) →
    Room (assign (pos d) v c0) →
    ∃ rank : Marker → ℝ, (∀ e, rank e ∈ field) ∧
      (∀ e, SmallRat (Nat.card Marker+1) (rank e)) ∧
      Spacing M (slots Marker) (joined S.order (pos d) v c0)
        (rimPos sel (assign (pos d) v c0)) rank ∧
      SortedBy M (rimPos sel (assign (pos d) v c0)) rank := by
  let move := fun r => D.scaffold X pos δ S h ν depth d r τ
  let rim := fun r => rimPos sel (move r)
  have lim (x) : Tendsto (fun r => move r x) (𝓝[>] 0) (𝓝 (P x)) :=
    (D.scaffold_cont X pos δ S h ν depth d τ x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have top := (s none).rise
  have sta := stableCore M (scaffold_inj k u top o p) (contains_point (S := S) u)
    (scaffold_top k top) p.high move lim
  have l (i j) : Tendsto (fun r => rim r i j) (𝓝[>] 0) (𝓝 (rimPos sel P i j)) :=
    lim (socket sel i j)
  have spaces := p.spacing (F := SideSet) rim l
  have ready : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ e, ∃ y, DiskSection.Ready M (slots Marker) (rim r e) y := by
    refine eventually_all.mpr fun e => ?_
    exact ((p.shape e).ready (by linarith [p.big]) (by linarith [slots_one Marker]) (p.high e)
      (fun r => rim r e) (l e)).mono fun _ h => ⟨_,h⟩
  filter_upwards [sta,spaces,ready,p.by_angle rim l] with r stable gap ok angle c0
  intro v eq deck raised core
  have id0 : move r = assign (pos d) v c0 := D.scaffold_eq X pos δ S h ν depth d r τ c0 eq
  have real : Room (move r) := by rw [id0]; exact core
  have screens := all_screens g k u s o p a r eq deck raised ok (stable real)
  have same : rim r = rimPos sel (assign (pos d) v c0) := congrArg (rimPos sel) id0
  rw [same] at gap angle
  exact ⟨_,fun _ => field.add_mem (natCast_mem field _) field.one_mem,
    numbering_cost θ _,gap _ screens,angle⟩

theorem screen_spacing
    (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d)
    (u : A.Upright (X d) (pos d) (δ d) w)
    (s : ∀ j, Small (D.rate j) h 0)
    (o : O) (p : Reference M (D.H+h) θ (rimPos sel P))
    (a : A.plan.Under A.plates.special sel Y Y0)
    (field : Subfield ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ c0 : Cladding A.WallIndex sel,
    let v := D.platform X pos δ S h ν d r
    (∀ c m i, c0.loc c (.inr (m,i)) = D.realPoint X pos δ S h ν depth d r τ (.inr (m,c)) i) →
    A.plan.Decked A.plates.special sel S.order v c0 →
    (∀ c, (c0.frame c).Raised) →
    Room (assign (pos d) v c0) →
    ∃ rank : Marker → ℝ, (∀ e, rank e ∈ field) ∧
      (∀ e, SmallRat (Nat.card Marker+1) (rank e)) ∧
      Spacing M (slots Marker) (joined S.order (pos d) v c0)
        (rimPos sel (assign (pos d) v c0)) rank := by
  filter_upwards [screen_spacing_rank g k u s o p a field] with r z c0
  intro v q d e t
  obtain ⟨w,j,c,y,_⟩ := z c0 q d e t
  exact ⟨w,j,c,y⟩

end VertexDecision.Cap.Pins.Parameters
