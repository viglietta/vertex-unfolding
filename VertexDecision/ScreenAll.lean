import VertexDecision.ScreenOriginal
import VertexDecision.ScreenPatch
import VertexDecision.LocalScreen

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

theorem local_clear (mp : 0 < M)
    (v : Apex A) (order : Ordinary A.WallIndex sel → Bool)
    (deck : A.plan.Decked A.plates.special sel order v C)
    (raised : ∀ c, (C.frame c).Raised)
    (x : A.Bottom → V3) (c : Ordinary A.WallIndex sel) (l m : Row)
    (ready : ∃ g, DiskSection.Ready M (slots Marker)
      (rimPos sel (assign x v C) (Patch.tag m c)) g) :
    Screen M {y | joined order x v C (topIndex sel (.inr (l,c))) y}
      (Set.range (rimPos sel (assign x v C) (Patch.tag m c))) := by
  have eq : rimPos sel (assign x v C) (Patch.tag m c) =
      (fun i => C.loc c (.inr (m,i))) := funext (on_mark v C m c)
  rw [eq] at ready ⊢
  obtain ⟨g,good⟩ := ready
  unfold joined assign
  rw [A.plan.roof_eq,deck.cell_face]
  exact Patch.Frame.screen (raised c) (deck.short c) (deck.good c) mp (slots_one _) l m good

theorem all_screens
    (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d)
    (u : A.Upright (X d) (pos d) (δ d) w)
    (s : ∀ j, Small (D.rate j) h 0)
    (o : O) (p : Reference M (D.H+h) θ (rimPos sel P))
    (a : A.plan.Under A.plates.special sel Y Y0)
    (r : ℝ)
    (eq : ∀ c m i, C.loc c (.inr (m,i)) = D.realPoint X pos δ S h ν depth d r τ (.inr (m,c)) i)
    (deck : A.plan.Decked A.plates.special sel S.order (D.platform X pos δ S h ν d r) C)
    (raised : ∀ c, (C.frame c).Raised)
    (ready : ∀ e, ∃ y, DiskSection.Ready M (slots Marker) (rimPos sel (D.scaffold X pos δ S h ν depth d r τ) e) y)
    (stable : ∀ f e, Compatible (D.H+h) {x | Walls P f x} (Set.range (rimPos sel P e)) →
      Screen M {x | Walls (D.scaffold X pos δ S h ν depth d r τ) f x}
        (Set.range (rimPos sel (D.scaffold X pos δ S h ν depth d r τ) e))) :
    ∀ f e, Screen M {x | joined S.order (pos d) (D.platform X pos δ S h ν d r) C f x}
      (Set.range (rimPos sel (assign (pos d) (D.platform X pos δ S h ν d r) C) e)) := by
  rw [D.scaffold_eq X pos δ S h ν depth d r τ C eq] at stable ready
  intro f e
  have lookup : (∃ i, e = Cap.along i) ∨ ∃ m c, e = Patch.tag m c := by
    rcases e with (i|c|c|c)|c|c
    · exact .inl ⟨_,rfl⟩
    · exact .inr ⟨0,_,rfl⟩
    · exact .inr ⟨1,_,rfl⟩
    · exact .inr ⟨2,_,rfl⟩
    · exact .inr ⟨3,_,rfl⟩
    exact .inr ⟨4,_,rfl⟩
  rcases lookup with ⟨i,rfl⟩|⟨m,c,rfl⟩
  · exact stable _ _ (original_compatible g k u s o p a C f i)
  rcases patch_compatible g k u s o a C f m c with h|⟨l,rfl⟩
  · apply stable
    have e : rimPos sel P (Patch.tag m c) = Mouth (.inr (m,c)) := by
      funext i
      change Mouth (Patch.read (Patch.tag m c)) i = _
      rw [read_tag]
    rw [e]
    exact h
  exact local_clear (by linarith [p.big]) _ _ deck raised _ c l m (ready _)

end VertexDecision.Cap.Pins.Parameters
