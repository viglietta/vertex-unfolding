import VertexDecision.TrimPlateFaces

namespace VertexDecision
open Flare

def Instance.preserves (P : Instance) {U : Type} (e : U ↪ P.F) : Prop :=
  ∀ d : Development (FaceOn (ETR.spatial ∘ P.coord) P.uses), d.connected →
    ∃ v : Development (fun u => FaceOn (ETR.spatial ∘ P.coord) P.uses (e u)),
      v.connected ∧ ∀ u, v.place u = d.place (e u)

end VertexDecision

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

theorem preserved {a : ℝ} {y : Pt → V3}
    (h : Trim.Global c.M c.q Wall (rimPos c.sel c.p) c.rank b g W)
    (large : ∀ d, c.t ≤ b.t d) (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (pos : 0 < a) (eq : y = Dilation.mul a Body)
    (d : Development (FaceOn y FlagsAt)) (conn : d.connected) :
    ∃ v : Development (fun i => FaceOn y FlagsAt (c.originalFace i)),
      v.connected ∧ ∀ i, v.place i = d.place (c.originalFace i) := by
  let key (k : K) : Pt := .inl (.inr (A.point (A.pin (.inl k))))
  have undo : Dilation.mul a⁻¹ y = Body := by
    rw [eq]
    exact funext fun _ => inv_smul_smul₀ pos.ne' _
  have pins : ∀ v : Development (FaceOn (Dilation.mul a⁻¹ y) FlagsAt), v.connected →
      ∀ k, v.place (c.originalFace (A.graph.left k)) (Dilation.mul a⁻¹ y (key k)) =
        v.place (c.originalFace (A.graph.right k)) (Dilation.mul a⁻¹ y (key k)) := by
    rw [undo]
    exact c.ready.core.trim_placement (δ:=4*c.L) h c.G c.ready.spans A.plates rfl _
      (A.side_anchor privateStart) (c.ready.clear.reindex _)
      (fun i => (Shell.range_bound c.ready.far _).trans (large i))
  have meet (k : K) :
      d.place (c.originalFace (A.graph.left k)) (y (key k)) =
      d.place (c.originalFace (A.graph.right k)) (y (key k)) :=
    (Dilation.carry_eq (inv_pos.mpr pos) d _ _ _ _).mp (pins _ conn k)
  have l (k : K) : FaceOn y FlagsAt (c.originalFace (A.graph.left k)) (y (key k)) :=
    ⟨key k,⟨_,A.first k,rfl⟩,rfl⟩
  have r (k : K) : FaceOn y FlagsAt (c.originalFace (A.graph.right k)) (y (key k)) :=
    ⟨key k,⟨_,A.second k,(A.joint k).symm⟩,rfl⟩
  refine ⟨⟨fun i => d.place (c.originalFace i),fun i => d.rigid _,
    fun _ _ ne => d.apart _ _ (c.original_inj.ne ne),A.graph.Adj,?_⟩,A.tree.1,fun _ => rfl⟩
  rintro i j ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨_,l k,r k,meet k⟩
  exact ⟨_,r k,l k,(meet k).symm⟩

end
end VertexDecision.Cap.Pins.StripCore
