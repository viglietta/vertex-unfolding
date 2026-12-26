import VertexDecision.DiskShortMount
import VertexDecision.DiskShortArmsShield
import VertexDecision.DiskShortReal

noncomputable section
namespace VertexDecision.Cap
open Flare DiskSection Outline
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 180000

private theorem direct {U E D S K : Type}
    {face : Shell.All U E D S → V3 → Prop} {J : Links U K} {v : K → V3}
    (dev : Development face)
    (h : Shell.keeps (face:=face) (Shell.cut dev) J v) :
    ∀ k, dev.place (Shell.plate (J.left k)) (v k) = dev.place (Shell.plate (J.right k)) (v k) := h

private theorem read {U E D K : Type} [Fintype U] {i l : Fintype E} {k : Fintype D}
    {M q δ : ℝ} {walls : Shell.Core U E → V3 → Prop}
    {rim : D → Fin 3 → V3} {rank : D → ℝ} {b : Batch D} {g : D → Fin 3} {W : D → V3}
    {G : Links D E} {J : Links U K} {s : E} {root : U} {v : K → V3}
    (r : @Shell.Rims U E D ShortBand.Panel i k (ShortBand.faces b g W walls) G s root)
    (h : ShortBand.Global M q walls rim rank b g W) (frame : Frames walls rim)
    (c : @Shell.Clear U E D _ l M δ walls rim s)
    (far : ∀ d, 2*M*@Shell.range U E _ l δ ≤ b.t d)
    (j : Shell.Contacts (ShortBand.faces b g W walls) J v)
    (dev : Development (ShortBand.faces b g W walls)) (conn : dev.connected) :
    ∀ k, dev.place (Shell.plate (J.left k)) (v k) = dev.place (Shell.plate (J.right k)) (v k) := by
  let _ := i
  let _ := k
  exact direct dev (Shell.Clear.short_extract r h frame (c.reindex i)
    (fun d => Shell.range_bound (far d) i) j dev conn).2

namespace Outline
variable {V T P B U K R : Type} {r : T}
variable {L : Outline V T P} {special : P} {sel : Nonroot r → Fin 3}
variable {order : Ordinary P sel → Bool}
variable [Fintype P] [Fintype T] [Fintype U]
variable {C : Walls.Base L.perm B U} {count : Fintype.card T + 2 = Fintype.card (Option P)}
variable {pos : CoreV V P B sel → V3}
variable {g : UnitDisk P sel → Fin 3} {W : UnitDisk P sel → V3}
variable {M q δ : ℝ} {rank : UnitDisk P sel → ℝ} {b : Batch (UnitDisk P sel)}

local notation "Core" => L.coreFace special sel order C count pos
local notation "Actual" => FaceOn (shortened sel pos b g W) (L.shortUses special sel order b.sort C count g)

theorem CoreGeometry.short_placement (core : L.CoreGeometry special sel order C count pos)
    (h : ShortBand.Global M q Core (rimPos sel pos) rank b g W)
    (G : Links T (Nonroot r)) (conn : G.Connected)
    (A : Plates U K B R) (eq : C.plate = A.uses)
    (root : U) (anchor : L.PrivateAnchor special C root)
    (clear : Shell.Clear M δ Core (rimPos sel pos) (along (second special)))
    (far : ∀ d, 2*M*Shell.range U (SurfaceE P sel) δ ≤ b.t d) :
    ∀ dev : Development Actual, dev.connected →
      ∀ k, dev.place (Shell.plate (A.graph.left k)) (outlineFloor pos (A.point (A.left k))) =
        dev.place (Shell.plate (A.graph.right k)) (outlineFloor pos (A.point (A.left k))) := by
  have j := L.short_mounts special sel order b.sort C count g _ (short_distinct core h) G conn root anchor
  rw [short_faces h] at j
  let P' := fun F : ShortF U P sel → V3 → Prop =>
    ∀ dev : Development F, dev.connected →
      ∀ k, dev.place (Shell.plate (A.graph.left k)) (outlineFloor pos (A.point (A.left k))) =
        dev.place (Shell.plate (A.graph.right k)) (outlineFloor pos (A.point (A.left k)))
  have j' := core.contacts A eq b
  have hits : Shell.Contacts (ShortBand.faces b g W Core) A.graph
      (fun k => outlineFloor pos (A.point (A.left k))) := ⟨j'.tree,j'.left,j'.right,j'.only⟩
  have t : P' (ShortBand.faces b g W Core) := by
    intro d c
    have answer := @read U (SurfaceE P sel) (UnitDisk P sel) K _ _ _ _ M q δ Core
      (rimPos sel pos) rank b g W (L.structureGraph special G sel order) A.graph
      (along (second special)) root (fun k => outlineFloor pos (A.point (A.left k))) j h
      core.frame clear far hits
    exact answer d c
  exact Eq.mpr (congrArg P' (short_faces h)) t

end Outline
end
end VertexDecision.Cap
