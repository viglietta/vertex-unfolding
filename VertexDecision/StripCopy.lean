import VertexDecision.StripBuildSchedule
import VertexDecision.VariantScale

noncomputable section
namespace VertexDecision.Cap.Pins.StripCore
open Flare Outline DiskSection Variants
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000

variable {U K R : Type} {A : Pins U K R} [Fintype R] [Fintype U] [Fintype K]
    (c : A.StripCore)

local notation "Disk" => UnitDisk A.WallIndex c.sel
local notation "BatchAt" => Batch (UnitDisk A.WallIndex c.sel)
local notation "Pt" => A.FinalVertices c.sel
local notation "Face" => A.FinalFaces c.sel
local notation "Coord" => install c.sel c.p

theorem paper_of_shell {C : R → V2} (metric : A.congruent C (outlineFloor c.p))
    (b : BatchAt) {n : ℕ} {x : Pt → ETR.Point} {a : ℕ}
    (ha : 0 < a) (eq : ETR.spatial ∘ x = Dilation.mul (a:ℝ) (Coord b))
    (h : c.lifted b n (ETR.spatial ∘ x))
    (d : Development (FaceOn (Coord b) (c.uses b))) (conn : d.connected) :
    A.Paper C := by
  have p : (0:ℝ) < a := by exact_mod_cast ha
  have held := h.2.2.2.2
  rw [eq] at held
  have pins (i : K) := (Dilation.carry_eq p d _ _ _ _).mp
    (held (Dilation.carry p d) conn i)
  let f (u : U) := d.place (Shell.plate u)
  let g (i : R) := f (A.owner i) (outlineFloor c.p (A.point i))
  have contains (u : U) (y : V3) (hy : A.baseFace (outlineFloor c.p) u y) :
      FaceOn (Coord b) (c.uses b) (Shell.plate u) y := by
    obtain ⟨i,hi,rfl⟩ := hy
    exact ⟨.inr i,hi,rfl⟩
  refine ⟨g,?_,?_,?_⟩
  · intro i j e
    have ri := contains _ _ ((base_corner _ _).mpr ⟨i,e,rfl⟩)
    have rj := contains _ _ ((base_corner _ _).mpr ⟨j,rfl,rfl⟩)
    unfold g f
    rw [e,d.rigid _ _ _ ri rj,metric _ _ e]
  · intro u v ne
    have rep := at_corner (b := outlineFloor c.p) (A:=A) (g:=g) f (fun _ => rfl)
    have sub (i : U) : A.printFace g i ⊆
        polygon (FaceOn (Coord b) (c.uses b) (Shell.plate i)) (f i) := by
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
