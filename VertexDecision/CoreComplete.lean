import VertexDecision.CoreGeometry
import VertexDecision.Span

noncomputable section
namespace VertexDecision.Slice
open Flare
open scoped Classical

theorem Meet.identify {I : Type} {Y : I → V2} {P Q : Set I} {i j : I}
    (m : Meet Y P Q) (p : Proper Y P) (q : Proper Y Q)
    (a : i ∈ P) (b : j ∈ Q) (e : Y i = Y j) : i = j := by
  have k := m (Y i) (subset_convexHull ℝ _ ⟨i,a,rfl⟩) (subset_convexHull ℝ _ ⟨j,b,e.symm⟩)
  obtain ⟨f,l,h⟩ := mask p Q
  have t : 0 ≤ -f (Y i) := by
    apply (high _ (neg l) _ Set.univ _ k).1
    rintro _ ⟨u,⟨i',j'⟩,rfl⟩
    exact ⟨by rw [h u i',ite_eq_left j']; simp,fun _ => Set.mem_univ _⟩
  have u : i ∈ Q := by
    by_contra n
    rw [h i a,ite_eq_right n] at t
    norm_num at t
  exact q.injective u b e

end VertexDecision.Slice

namespace VertexDecision.Cap.Outline
open Flare Patch Slice

theorem Overlay.injective {V T P : Type} {L : Outline V T P} {special : P}
    {low : V → V2} {u : Side T → V2} {mouth : Bool → P → Bool → V2}
    {N : Bool × P → V2} {d : ℝ} {v : Corner V T P → V3}
    (g : L.Overlay special low u mouth N d v) (live : Function.Surjective (L.base ∘ L.wall)) :
    Function.Injective v := by
  have p (i) : Slice.Proper (flatPlan v) (marks (L.roof special i)) :=
    ⟨_,_,_,rfl,g.orient i false⟩
  intro i j e
  obtain ⟨a,ha⟩ := L.old_present special live i
  obtain ⟨b,hb⟩ := L.old_present special live j
  exact (g.triangles a b).identify (p a) (p b) ha hb (congrArg Separation.xy e)

end VertexDecision.Cap.Outline

namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Slice Plates WallLine Outline Filter _root_.Topology
open scoped Classical

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3}
variable {δ : ℝ → ℝ} {w : U → ℝ} {ε h r d : ℝ}
open Flare.Sections (Form)
set_option synthInstance.maxSize 16384

variable {v : Apex A} {T : A.Tile} {sel : Nonroot T → Fin 3}
variable {order : Ordinary A.WallIndex sel → Bool} {C : Cladding A.WallIndex sel}
variable [Fintype K] [Fintype U]

variable {hub : Side A.Tile → V2} {N : Bool × A.WallIndex → V2} {Z : ℝ}

variable (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d)
variable (u : A.Upright (X d) (pos d) (δ d) w)
variable (m : D.Attached X pos δ h r d v)
variable (s : ∀ j, Small (D.rate j) h r) (pr : 0 < r)
variable (cl : A.Cluster (D.yard X pos h r d))
variable (z : Levels v C D.H Z) (deck : A.plan.Decked A.plates.special sel order v C)
variable (o : A.plan.Overlay A.plates.special (D.low X pos d) hub (D.lifted X pos h r d) N (δ d) v)
variable (test : ∀ j, A.plan.WallTest A.plates.special sel v j ((D.frame X pos d j).level (δ d)))
local notation "F" => D.frame X pos d
local notation "W" => faceWall order (pos d) v C
local notation "Q" => A.plan.roofFace A.plates.special sel order v C
local notation "J" => joined order (pos d) v C
local notation "P" => assign (pos d) v C
local notation "Y" => D.yard X pos h r d

set_option maxHeartbeats 800000

local notation "Uses" => A.plan.coreUses A.plates.special sel order A.foundation A.tile_count
local notation "Edge" => A.plan.coreEdge A.plates.special sel order A.foundation A.tile_count
local notation "Wall" => fun j => (Sum.inr (wallIndex A.plates.special sel j) : CoreF U A.WallIndex sel)
local notation "Tip" => fun f => (topIndex sel f : CoreF U A.WallIndex sel)
local notation "Node" => CoreV (Belt R) A.WallIndex A.Bottom sel
variable (bend : A.Folded (X d) (pos d) D.H (D.low X pos d))
variable {G : Links A.Tile (Nonroot T)} (hit : A.plan.Hits G sel) (tree : G.Tree)

include g k u m s pr cl z deck o test bend hit tree in
theorem Attached.complete_core :
    A.plan.CoreGeometry A.plates.special sel order A.foundation A.tile_count P :=
  m.geometry g k u s pr cl z deck o test bend hit tree (o.injective A.complete)

end VertexDecision.Cap.Pins.Parameters
