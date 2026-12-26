import VertexDecision.BasePins

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore)

local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "Cut" => splitEdge A.sideLabel c.sel
local notation "Wall" => A.strip.coreFace A.sideLabel c.sel c.order A.stripBase A.tile_count c.p
local notation "Pt" => TrimV (Low (R:=R)) A.WallIndex A.Bottom c.sel
local notation "Face" => TrimF U A.WallIndex c.sel


local notation "Uses" => A.strip.trimUses A.sideLabel c.sel c.order
local notation "Edge" => A.strip.trimEdge A.sideLabel c.sel c.order

variable {c} {b : Batch (UnitDisk A.WallIndex c.sel)}
    {g : UnitDisk A.WallIndex c.sel → Fin 3} {W : UnitDisk A.WallIndex c.sel → V3}

local notation "Body" => trimmed c.sel c.p b g W
local notation "FlagsAt" => Uses b.sort A.stripBase A.tile_count g
local notation "Adj" => Edge b.sort A.stripBase A.tile_count g

variable (c)

def originalFace (i : U) : Face := Shell.plate i

theorem original_inj : Function.Injective c.originalFace := by
  exact fun _ _ e => Sum.inl.inj (Sum.inl.inj e)

variable {c}

theorem face_base {a : ℝ} {y : Pt → V3} (eq : y = Dilation.mul a Body) :
    (fun i => FaceOn y FlagsAt (c.originalFace i)) =
      FaceOn (Dilation.mul a (outlineFloor c.p)) A.plates.uses := by
  rw [eq]
  funext i
  ext p
  constructor
  · rintro ⟨((z|x)|d),hx,hp⟩
    · contradiction
    · exact ⟨x,hx,hp⟩
    contradiction
  rintro ⟨x,hx,hp⟩
  exact ⟨.inl (.inr x),hx,hp⟩

theorem base_iff {a : ℝ} {y : Pt → V3} (pos : 0 < a)
    (eq : y = Dilation.mul a Body) (inj : Function.Injective y)
    {C : R → V2} (metric : A.congruent C (outlineFloor c.p)) :
    A.Paper C ↔ ∃ d : Development (fun i => FaceOn y FlagsAt (c.originalFace i)), d.connected := by
  have distinct : Function.Injective (outlineFloor c.p) := by
    intro i j h
    rw [eq] at inj
    have e : Dilation.mul a Body (.inl (.inr i)) = Dilation.mul a Body (.inl (.inr j)) :=
      congrArg (fun v : V3 => a • v) h
    exact Sum.inr.inj (Sum.inl.inj (inj e))
  rw [face_base (g:=g) eq,← Dilation.equivalent (A.owner A.root) pos distinct,
    ← original_connected (A:=A) (pos:=c.p) distinct]
  exact (original_iff metric).symm

end
end VertexDecision.Cap.Pins.StripCore
