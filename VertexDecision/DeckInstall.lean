import VertexDecision.DeckGrid
import VertexDecision.UniformClip
import VertexDecision.CoreComplete

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 800000

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3} {δ : ℝ → ℝ}
variable {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}
variable {h ν depth d r : ℝ} {τ : A.Lift sel}

local notation "P" => D.platform X pos δ S h ν d r
local notation "F" => D.facePlan X pos δ S h ν d r τ
local notation "L" => A.plan.arranged A.plates.special sel S.order
variable (s : ∀ i, Small (D.rate i) h r) (pr : 0 < r)
variable (o : A.plan.Overlay A.plates.special (D.low X pos d) (D.centers X pos S ν d)
  (D.lifted X pos h r d) (D.dips X pos S h ν d r) (δ d) (D.platform X pos δ S h ν d r))

variable (ct : r < 1/4) (f : D.Prepared X pos S) (dp : 0 < depth) (dn : depth < 1/3)

local notation "C" => panels s pr o ct depth τ

include f dp dn in
theorem panels_small (c : Ordinary A.WallIndex sel) (m : Row) (i : Fin 3) :
    0 < (C).rates c m i * (C).depth c ∧ (C).rates c m i * (C).depth c < 1/3 := by
  change 0 < (F c).clipRate r (S.patch c).rates m i * depth ∧
    (F c).clipRate r (S.patch c).rates m i * depth < 1/3
  rw [f.equal]
  unfold Blueprint.clipRate
  split
  · exact ⟨mul_pos pr dp,(mul_lt_of_lt_one_left dp (ct.trans (by norm_num))).trans dn⟩
  simpa using And.intro dp dn

include f dp dn in
theorem panels_short (c : Ordinary A.WallIndex sel) : Patch.Frame.Short ((C).rates c) ((C).depth c) :=
  fun m i => let p := panels_small s pr o ct f dp dn (τ := τ) c m i
             ⟨p.1,p.2.trans (by norm_num)⟩

include f dp dn in
theorem panels_good (c : Ordinary A.WallIndex sel) : Certified ((C).loc c) :=
  ((C).frame c).uniform_certified ((C).cuts c) ((C).rates c) ((C).depth c)
    (panels_small s pr o ct f dp dn (τ := τ) c)

theorem panels_levels (tiny : h < 1/4) : Levels P C D.H (D.upperLine h r) := by
  apply peak_levels s (by linarith only [tiny])
  · exact fun c => lt_add_of_pos_right _ (nudge_range (τ c) pr).1
  intro c
  change D.H + h*(1+r) + nudgeHeight (τ c) r < D.H + 1
  linarith only [tiny,ct,(nudge_range (τ c) pr).2,mul_lt_mul_of_pos_right tiny pr]

variable [Fintype K] [Fintype U] {w : U → ℝ} {ε : ℝ}

structure Deck (D : A.Parameters) (X : ℝ → A.Bottom → V2) (pos : ℝ → A.Bottom → V3)
    (δ : ℝ → ℝ) (S : A.Design sel) (h ν depth d r : ℝ) (τ : A.Lift sel)
    (sheeting : Cladding A.WallIndex sel) : Prop where
  rim : ∀ c m i, sheeting.loc c (.inr (m,i)) = D.realPoint X pos δ S h ν depth d r τ (.inr (m,c)) i
  placed : D.Attached X pos δ h r d (D.platform X pos δ S h ν d r)
  levels : Levels (D.platform X pos δ S h ν d r) sheeting D.H (D.upperLine h r)
  decked : A.plan.Decked A.plates.special sel S.order (D.platform X pos δ S h ν d r) sheeting
  raised : ∀ c, (sheeting.frame c).Raised
  test : ∀ i, A.plan.WallTest A.plates.special sel (D.platform X pos δ S h ν d r) i
    ((D.frame X pos d i).level (δ d))
  core : A.plan.CoreGeometry A.plates.special sel S.order A.foundation A.tile_count
    (assign (pos d) (D.platform X pos δ S h ν d r) sheeting)


theorem Built.deck (g : D.Built X pos δ w ε) (p : D.Prepared X pos S) (k : D.Aligned X pos ε d)
    (u : A.Upright (X d) (pos d) (δ d) w)
    (small : ∀ i, Small (D.rate i) h r) (positive : 0 < r) (lt : r < 1/4) (tiny : h < 1/4)
    (pd : 0 < depth) (nd : depth < 1/3)
    (cl : A.Cluster (D.yard X pos h r d))
    (ol : A.plan.Overlay A.plates.special (D.low X pos d) (D.centers X pos S ν d)
      (D.lifted X pos h r d) (D.dips X pos S h ν d r) (δ d) P)
    (bend : A.Folded (X d) (pos d) D.H (D.low X pos d))
    {G : Links A.Tile (Nonroot j)} (hit : A.plan.Hits G sel) (tree : G.Tree) :
    ∃ t : A.Lift sel, ∃ B : Cladding A.WallIndex sel, D.Deck X pos δ S h ν depth d r t B := by
  obtain ⟨t,up,sk⟩ := deck_grid small positive ol
  let B := panels small positive ol lt depth t
  have v : A.plan.Decked A.plates.special sel S.order P B :=
    ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,
      fun c => deck_internal small positive ol c (t c),
      panels_short small positive ol lt p pd nd (τ := t),
      panels_good small positive ol lt p pd nd (τ := t),up,sk,ol.orient,ol.triangles⟩
  have a : D.Attached X pos δ h r d P := D.peak_attached X pos δ h r d _ _
  have z : Levels P B D.H (D.upperLine h r) := panels_levels small positive ol lt tiny
  have wtest := peak_test sel (g.rising k).1 small ol
  exact ⟨t,B,panels_rim small positive ol lt,a,z,v,
    fun c => deck_raised small positive ol c (t c),wtest,
    a.complete_core g k u small positive cl z v ol wtest bend hit tree⟩

end VertexDecision.Cap.Pins.Parameters
