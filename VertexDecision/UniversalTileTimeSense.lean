import VertexDecision.UniversalTileTimeTable

noncomputable section
namespace VertexDecision.Universal.TileTime
open Flare Trace Trace.Build Tilt Fabric Distance
open VertexDecision.Array (Equation)

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Regular (simple Arrives socket other reaches cell edge)
open Wire (Sheet route)
open scoped Classical

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q} {e : Rail u h Q}

def sense (preset : Sheet u h Q → Bool) (i : Sheet u h Q) :=
  match i with
  | .inl (.inl (.inr k)) => set (.inl k : Rail u h Q) (preset i)
  | .inl (.inr (.inl (s,false))) => set (.inr (.inl s) : Rail u h Q) (preset i)
  | _ => preset i

theorem sense_edge (preset : Sheet u h Q → Bool) (e : Rail u h Q) :
    sense preset (edge e) = set e (preset (edge e)) := by
  rcases e with k|s|l
  · rfl
  · rfl
  exact (free l _).symm

theorem sense_tail (preset : Sheet u h Q → Bool) (l : Lattice.LeadsOf u h Q) :
    sense preset (.inl (Wire.tail l)) = preset (.inl (Wire.tail l)) := rfl

theorem sense_device (preset : Sheet u h Q → Bool) (i : Lattice.Parts Q) :
    sense preset (.inr i) = preset (.inr i) := rfl

def Compatible (a : Sheet u h Q → Bool) :=
  ∀ (v : Distance.Block Q) (e : Rail u h Q) (f : Bool), ¬ simple h v →
    Block.cell v = socket e f → Bough.Accept v e f (a (edge e))

theorem compatible (preset : Sheet u h Q → Bool) : Compatible (sense preset) := by
  intro v e f t a
  rw [sense_edge]
  exact accepted t a _

variable {L : ℚ}
open Regular (fitsAt fork)

def tile (a : Sheet u h Q → Bool) (big : (40000:ℚ) ≤ L) (v : Distance.Block Q) :
    Outline (route u h Q).board u (cell h v) :=
  if t : simple h v then Regular.install h v (Regular.mask a v) (Regular.few a t)
    (by exact_mod_cast big : 40000 ≤ (L:ℝ)) else fork h v big

theorem frame (big : (40000:ℚ) ≤ L) {a : Sheet u h Q → Bool} (ok : Compatible a)
    (v : Distance.Block Q) : fitsAt a L (cell h v) (tile a big v) := by
  rw [tile]
  split
  · exact Regular.mounted big a ‹_›
  rename_i t
  intro k x g b
  obtain ⟨e,f,eq,rfl,rfl⟩ := Regular.pair g
  obtain ⟨j,p,z⟩ := ok v e f t eq
  let T := Bough.pose h v
  change ∀ y ∈ Stock.shown L 0 (.inl true),
    embed (((connectors h Q).part (edge e) (Regular.active e)).axes (a (edge e)) (Rail.tip e f))
      (atCorner (Tines.shift T (Block.cell v)) (Lattice.unit u)⁻¹ (Rail.tip e f))
      (factor L) y ∈ convexHull ℝ (Lock.Plate.corners (Tines.outline T L))
  rw [Regular.axes,z,Regular.lines _ _ _ eq,Tines.post T (L:ℝ) h p,Tines.corners]
  exact Tines.held T big j

end VertexDecision.Universal.TileTime
