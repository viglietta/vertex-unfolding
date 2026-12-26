import VertexDecision.DiskChoiceBridge
import VertexDecision.UniversalWideTimeRunway

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare DiskSection Patch
open scoped Classical
set_option synthInstance.maxSize 16384

variable {V T P B U : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) [Fintype P] [Fintype T]
    (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
    (pos : CoreV V P B sel → V3)

def BothEnds (M : ℝ) : Prop :=
  ∀ i pick, CopyAt (DiskArms.tilt M)
    (L.coreFace special sel order C count pos (Shell.filler (Patch.tag 1 i)))
    (pos (.inl (L.stamp special sel order i (choicePort pick 1 false false))))
    (pos (.inl (L.stamp special sel order i (choicePort pick 1 true false))))

end VertexDecision.Cap.Outline

namespace VertexDecision.Universal.WideTime
open Flare Cap Cap.Pins Cap.Outline Cap.Patch DiskSection
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option Elab.async false

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]

def ChoiceRun (A : Pins U K R) (_task : Prop) (_n : ℕ) {j : A.Tile}
    (sel : Nonroot j → Fin 3) (_G : Links A.Tile (Nonroot j))
    (order : Ordinary A.WallIndex sel → Bool)
    (v : CoreV (Plates.Belt R) A.WallIndex A.Bottom sel → V3) (M _t : ℝ) :=
  A.strip.BothEnds A.sideLabel sel order A.stripBase A.tile_count v M

section
variable {U K R : Type} {A : Pins U K R} [Fintype R]
    {D : A.Parameters} {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
    {δ : ℝ → ℝ} {w : U → ℝ} {B L M ε ρ t h ν depth d r : ℝ}
    {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel} {n : ℕ}
variable [Fintype U] [Fintype K]
    {G : Links A.Tile (Nonroot j)} {τ : A.Lift sel}

local notation "Markers" => UnitDisk A.WallIndex sel
local notation "V" => Redrawn.Cap.Pins.Parameters.platform D X pos δ S h ν d r

theorem choose_ready {task : Prop} {b : R → V2}
    (a0 : Redrawn.Cap.Pins.Parameters.Executed D X pos δ w S B L M ε ρ h ν depth d r τ)
    (z : D.Tuned X pos δ w sel B L M t ε ρ) (_hit : A.strip.Hits G sel) (_tree : G.Tree)
    (_bound : 1 ≤ B)
    (_cong : A.congruent b (pos d)) (_back : A.Paper b → task) (_front : task → A.Paper b)
    (_costM : SmallRat n M) (_costT : SmallRat n t) (_count : Nat.card Markers+1 ≤ n)
    {Y : CoreV (Plates.Belt R) A.WallIndex A.Bottom sel → V3}
    (eq : ∀ C, Redrawn.Cap.Pins.Parameters.Deck D X pos δ S h ν depth d r τ C →
      ∀ y, Y y = Parameters.assign (pos d) V C y)
    (_points : ∀ C, Redrawn.Cap.Pins.Parameters.Deck D X pos δ S h ν depth d r τ C → ∀ y,
      SmallRat3 n (Parameters.assign (pos d) V C y)) :
    ChoiceRun A task n sel G S.order Y M t := by
  obtain ⟨a,C,rank,deck,_⟩ := a0
  have e := funext (eq C deck)
  subst Y
  have mp : 0 < M := by linarith only [z.big]
  have tilt : 0 < DiskArms.tilt M := by unfold DiskArms.tilt; positivity
  intro i pick
  have arrows := (Redrawn.Cap.Pins.Parameters.angles_iff.mp a.signs) τ i
  rw [← deck.patch_eq i] at arrows
  change CopyAt _ (A.strip.coreFace A.sideLabel sel S.order A.stripBase A.tile_count
    (Parameters.assign (pos d) V C) (topIndex sel (.inr (1,i))))
    (topPos V C (A.strip.stamp A.sideLabel sel S.order i (choicePort pick 1 false false)))
    (topPos V C (A.strip.stamp A.sideLabel sel S.order i (choicePort pick 1 true false)))
  unfold Parameters.assign
  have ready : A.strip.Decked A.sideLabel sel S.order V C := deck.decked
  rw [A.strip.roof_eq,ready.cell_face,ready.on_stamp,ready.on_stamp]
  exact arrows.carries_one (deck.decked.good i) tilt pick
end

open Lean StripBuild

set_option maxHeartbeats 2200000 in
run_cmd Lean.Elab.Command.liftCoreM <| do
  let mut tab := Std.HashMap.ofList [
    (``Redrawn.Cap.Pins.RawRun,``ChoiceRun),
    (``Redrawn.Cap.Pins.Parameters.Executed.raw_ready,``choose_ready)]
  for src in [``Redrawn.Cap.Pins.PricedData.deliver,``Redrawn.Scan.paint_ok,
      ``Redrawn.Scan.roof_ok,``Redrawn.Scan.layout_ok] do
    let .thmInfo v ← getConstInfo src | throwError "Expected a theorem"
    let name := src.replacePrefix `VertexDecision.Universal.Redrawn `VertexDecision.Universal.Switch
    addDecl <| .thmDecl { v with name, all := [name], type := retarget tab v.type, value := retarget tab v.value }
    tab := tab.insert src name

end VertexDecision.Universal.WideTime
