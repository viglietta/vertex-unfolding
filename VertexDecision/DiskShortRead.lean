import VertexDecision.DiskShortForce
import VertexDecision.StripCopy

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
local notation "Pt" => ShortV (Low (R:=R)) A.WallIndex A.Bottom c.sel
local notation "Face" => ShortF U A.WallIndex c.sel


local notation "Uses" => A.strip.shortUses A.sideLabel c.sel c.order
local notation "Edge" => A.strip.shortEdge A.sideLabel c.sel c.order

variable {c} {b : Batch (UnitDisk A.WallIndex c.sel)}
    {g : UnitDisk A.WallIndex c.sel → Fin 3} {W : UnitDisk A.WallIndex c.sel → V3}

local notation "Body" => shortened c.sel c.p b g W
local notation "FlagsAt" => Uses b.sort A.stripBase A.tile_count g
local notation "Adj" => Edge b.sort A.stripBase A.tile_count g

theorem short_read {C : R → V2} (metric : A.congruent C (outlineFloor c.p))
    (h : ShortBand.Global c.M c.q Wall (rimPos c.sel c.p) c.rank b g W)
    (large : ∀ d, c.t ≤ b.t d) (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (d : Development (FaceOn Body FlagsAt)) (conn : d.connected) :
    A.Paper C := by
  have pins := c.ready.core.short_placement (δ:=4*c.L) h c.G c.ready.spans A.plates rfl _
    (A.side_anchor privateStart) (c.ready.clear.reindex _)
    (fun i => (Shell.range_bound c.ready.far _).trans (large i)) d conn
  let f (u : U) := d.place (Shell.plate u)
  let g (i : R) := f (A.owner i) (outlineFloor c.p (A.point i))
  have contains (u : U) (y : V3) (hy : A.baseFace (outlineFloor c.p) u y) :
      FaceOn Body FlagsAt (Shell.plate u) y := by
    obtain ⟨i,hi,rfl⟩ := hy
    exact ⟨.inl (.inr i),hi,rfl⟩
  refine ⟨g,?_,?_,?_⟩
  · intro i j e
    have ri := contains _ _ ((base_corner _ _).mpr ⟨i,e,rfl⟩)
    have rj := contains _ _ ((base_corner _ _).mpr ⟨j,rfl,rfl⟩)
    unfold g f
    rw [e,d.rigid _ _ _ ri rj,metric _ _ e]
  · intro u v ne
    have rep := at_corner (b := outlineFloor c.p) (A:=A) (g:=g) f (fun _ => rfl)
    have sub (i : U) : A.printFace g i ⊆
        polygon (FaceOn Body FlagsAt (Shell.plate i)) (f i) := by
      rw [← rep]
      exact convexHull_mono (Set.image_mono (fun _ e => contains _ _ e))
    exact (d.apart (Shell.plate u) (Shell.plate v)
      (by intro e; exact ne (Sum.inl.inj (Sum.inl.inj e)))).mono
      (interior_mono (sub u)) (interior_mono (sub v))
  intro i
  unfold g
  rw [A.first,A.second,← A.joint]
  exact pins i

end
end VertexDecision.Cap.Pins.StripCore
