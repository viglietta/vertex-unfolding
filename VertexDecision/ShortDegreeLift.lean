import VertexDecision.ShortDegreeGeometry
import VertexDecision.DiskRestriction
import VertexDecision.DiskSizes

noncomputable section
namespace VertexDecision.Cap
open Flare DiskSection Outline
open scoped Classical
section
attribute [-instance] Fintype.decidableMemRangeFintype
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 250000

private theorem direct {U E D S K : Type}
    {face : Shell.All U E D S → V3 → Prop} {J : Links U K} {v : K → V3}
    (dev : Development face)
    (h : Shell.keeps (face:=face) (Shell.cut dev) J v) :
    ∀ k, dev.place (Shell.plate (J.left k)) (v k) = dev.place (Shell.plate (J.right k)) (v k) := h

private theorem transfer {X : Type} {a b : Fintype X} {m : ℕ} {p : X → Prop}
    (h : @Flags.mass X a p ≤ m) : @Flags.mass X b p ≤ m := by
  rwa [Subsingleton.elim b a]

private theorem transfer_eq {X : Type} {a b : Fintype X} {m : ℕ} {p : X → Prop}
    (h : @Flags.mass X a p = m) : @Flags.mass X b p = m := by
  rwa [Subsingleton.elim b a]

namespace Outline
variable {V T P B U K R : Type} {r : T}
variable {L : Outline V T P} {special : P} {sel : Nonroot r → Fin 3}
variable {order : Ordinary P sel → Bool}
variable [Fintype P] [Fintype T] [Fintype U]
variable {C : Walls.Base L.perm B U} {count : Fintype.card T + 2 = Fintype.card (Option P)}
variable {pos : CoreV V P B sel → V3}
variable {M q δ : ℝ} {rank : UnitDisk P sel → ℝ} {b : Batch (UnitDisk P sel)}

local notation "Core" => L.coreFace special sel order C count pos
local notation "Actual" => L.shellFace special sel order b.sort C count (install sel pos b)

theorem CoreGeometry.same_placement (core : L.CoreGeometry special sel order C count pos)
    (h : b.Valid M q Core (rimPos sel pos) rank)
    (G : Links T (Nonroot r)) (conn : G.Connected)
    (A : Plates U K B R) (eq : C.plate = A.uses)
    (root : U) (anchor : L.PrivateAnchor special C root)
    (clear : Shell.Clear M δ Core (rimPos sel pos) (along (second special)))
    (far : ∀ d, 2*M*Shell.range U (SurfaceE P sel) δ ≤ b.t d) :
    ∀ dev : Development Actual, dev.connected →
      ∀ k, dev.place (Shell.plate (A.graph.left k)) (outlineFloor pos (A.point (A.left k))) =
        dev.place (Shell.plate (A.graph.right k)) (outlineFloor pos (A.point (A.left k))) := by
  have j := L.mounts special sel order b.sort C count _ (install_inj core h) G conn root anchor
  rw [install_faces h] at j
  let P' := fun F : IndexF U P sel → V3 → Prop =>
    ∀ dev : Development F, dev.connected →
      ∀ k, dev.place (Shell.plate (A.graph.left k)) (outlineFloor pos (A.point (A.left k))) =
        dev.place (Shell.plate (A.graph.right k)) (outlineFloor pos (A.point (A.left k)))
  have t : P' (b.faces Core) := by
    intro d c
    have z := (clear.extract j h core.frame far (core.contacts A eq b) d c).2
    exact direct d z
  exact Eq.mpr (congrArg P' (install_faces h)) t

end Outline

private theorem convert_limits {E U D : Type} [h : Fintype U] {a b : Fintype E}
    {M δ : ℝ} {w : Shell.Core U E → V3 → Prop} {r : D → Fin 3 → V3} {s : E} {t : D → ℝ}
    (g : @Shell.Clear U E D h a M δ w r s) (l : ∀ d, 2*M*@Shell.range U E h a δ ≤ t d) :
    @Shell.Clear U E D h b M δ w r s ∧ (∀ d, 2*M*@Shell.range U E h b δ ≤ t d) := by
  rw [Subsingleton.elim b a]
  exact ⟨g,l⟩

namespace Pins
variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R] (A : Pins U K R)
variable {r : A.Tile} (sel : Nonroot r → Fin 3) (order : Ordinary A.WallIndex sel → Bool)
    (pos : CoreV (Low (R:=R)) A.WallIndex A.Bottom sel → V3)
    {M q δ : ℝ} {rank : UnitDisk A.WallIndex sel → ℝ} {b : Batch (UnitDisk A.WallIndex sel)}

local notation "C" => A.stripBase
local notation "sp" => A.sideLabel
local notation "Core" => A.strip.coreFace sp sel order C A.tile_count pos
local notation "Actual" => A.strip.shellFace sp sel order b.sort C A.tile_count (install sel pos b)
local notation "Use" => A.strip.shellUses sp sel order b.sort C A.tile_count
local notation "Adj" => A.strip.shellEdge sp sel order b.sort C A.tile_count

theorem strip_lift
    (privateStart : ∀ k, A.pin k ≠ A.plates.start)
    (core : A.strip.CoreGeometry sp sel order C A.tile_count pos)
    (h : b.Valid M q Core (rimPos sel pos) rank)
    (G : Links A.Tile (Nonroot r)) (conn : G.Connected)
    (clear : Shell.Clear M δ Core (rimPos sel pos) (Cap.along (Cap.second sp)))
    (far : ∀ d, 2*M*Shell.range U (SurfaceE A.WallIndex sel) δ ≤ b.t d)
    (n : ℕ) (plates : ∀ u, Flags.mass (A.plates.uses u) ≤ n) :
    PolyhedralSphere Actual (install sel pos b) Use Adj ∧
    (∀ f, Flags.mass (Use f) ≤ max n 8) ∧
    (∀ v, Flags.mass (Adj v) ≤ 28) ∧
    (∀ d, Flags.mass (Adj (.inl (.inr (d,none)))) = 28) ∧
    (∀ dev : Development Actual, dev.connected →
      ∀ k, dev.place (Shell.plate (A.graph.left k)) (outlineFloor pos (A.point (A.pin (.inl k)))) =
        dev.place (Shell.plate (A.graph.right k)) (outlineFloor pos (A.point (A.pin (.inl k))))) := by
  have good := install_correct core h
  refine ⟨sphereFintype (A.strip_generated sp sel order b.sort good),
    fun f => transfer (A.strip.side_bound sp sel order b.sort C A.tile_count n plates f),
    fun v => transfer (A.strip_degree sp sel order b.sort good v),
    fun d => transfer_eq (A.strip_tip sp sel order b.sort good d),
    ?_⟩
  refine core.same_placement (δ:=δ) h G conn A.plates rfl _ (A.side_anchor privateStart) ?_ ?_
  · exact (convert_limits clear far).1
  · exact (convert_limits clear far).2

end Pins
end
end VertexDecision.Cap
