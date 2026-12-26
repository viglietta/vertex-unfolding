import VertexDecision.DiskShortRead
import VertexDecision.DiskShortStrict
import VertexDecision.VariantScale

noncomputable section
namespace VertexDecision.StrictTree
open Flare Variants
variable {F V : Type} {p : V → V3} {u : F → V → Prop} {a : ℝ}
    {z : F → V → V2} {T : Tree F}

theorem short_expand_layout (h : 0 < a) (m : Metric p u z) (x : Extreme u z) (e : Exact u z T) :
    Metric (Dilation.mul a p) u (grow a z) ∧ Extreme u (grow a z) ∧ Exact u (grow a z) T := by
  refine ⟨?_,?_,scaled_exact h e⟩
  · intro i j k u v
    have e := m i j k u v
    simp only [grow,Dilation.mul,sq2,sq3,dot2,dot3,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at e ⊢
    linear_combination a^2 * e
  intro f v k
  have lin : IsLinearMap ℝ (fun y : V2 => a • y) :=
    ⟨fun _ _ => smul_add _ _ _,fun t y => smul_comm a t y⟩
  obtain ⟨n,bad⟩ := x f v k
  have eq : rest u (grow a z) f v = (fun y : V2 => a • y) '' rest u z f v := by
    rw [rest,rest,Set.image_image]
    rfl
  rw [eq,← lin.image_convexHull]
  refine ⟨n.image _,?_⟩
  rintro ⟨y,w,hy⟩
  exact bad ((smul_right_injective V2 h.ne' hy : y = z f v) ▸ w)

end VertexDecision.StrictTree

namespace VertexDecision.Cap.Pins.StripCore
open StrictTree Flare Outline DiskSection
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
theorem short_local_paths (h : ShortBand.Global c.M c.q Wall (rimPos c.sel c.p) c.rank b g W)
    {a : ℝ} (pos : 0 < a) {y : Pt → V3}
    (eq : y = Dilation.mul a (shortened c.sel c.p b g W)) (i : Disk)
    (o : ShortBand.Index) :
    ∃ D, StrictTree.Metric (y ∘ Outline.shortPoint c.sel b.sort i) (ShortBand.has (g i)) D ∧
      Extreme (ShortBand.has (g i)) D ∧ StrictTree.Exact (ShortBand.has (g i)) D (ShortBand.Profile.Path.tree o) := by
  obtain ⟨_,D,_,m,x,e⟩ := (h.works i).strict (h.valid.positive i) o 0
  have z : y ∘ Outline.shortPoint c.sel b.sort i =
      Dilation.mul a ((ShortBand.profile b g i).pos (b.t i) (W i)) := by
    rw [eq]
    exact funext fun j => congrArg (fun v : V3 => a • v) (short_local h i j)
  rw [z]
  exact ⟨_,short_expand_layout pos m x e⟩

end
end VertexDecision.Cap.Pins.StripCore
