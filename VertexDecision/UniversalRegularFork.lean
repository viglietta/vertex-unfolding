import VertexDecision.UniversalRegularThin
import VertexDecision.UniversalBoughStem

noncomputable section
namespace VertexDecision.Universal.Regular
open Flare
open Lock.Plate (StrictSide Perimeter Trail Along)
set_option maxHeartbeats 1200000

open Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Distance (Block Rail)
open VertexDecision.Universal.Wire (Sheet Frame route)
variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {v : Distance.Block Q} {e : Rail u h Q} {x : XY}
set_option synthInstance.maxSize 16384

variable {L : ℚ}
set_option maxRecDepth 4096

def fork (h : 0 < u) (v : Distance.Block Q) (big : (40000:ℚ) ≤ L) :
    Fabric.Outline (route u h Q).board u (cell h v) :=
  Fabric.Tines.install (by exact_mod_cast big : (40000:ℝ) ≤ L) (Bough.leg h v) false h
    (Bough.faces h v) (controls v) (fun _ => connected_tip v)

def Agrees (sense : Sheet u h Q → Bool) := ∀ v : Distance.Block Q, Bough.Mark v →
  ∀ (e : Rail u h Q) (f : Bool), Block.cell v = socket e f →
    Bough.Accept v e f (sense (edge e))

theorem fork_ready (big : (40000:ℚ) ≤ L) {sense : Sheet u h Q → Bool} (ok : Agrees sense)
    (t : Bough.Mark v) : fitsAt sense L (cell h v) (fork h v big) := by
  intro k x g a
  obtain ⟨e,f,eq,rfl,rfl⟩ := pair g
  obtain ⟨j,p,z⟩ := ok v t e f eq
  let T := Bough.pose h v
  change ∀ y ∈ Stock.shown L 0 (.inl true),
    embed (((Fabric.connectors h Q).part (edge e) (active e)).axes (sense (edge e)) (Rail.tip e f))
      (atCorner (Fabric.Tines.shift T (Block.cell v)) (Lattice.unit u)⁻¹ (Rail.tip e f))
      (Fabric.factor L) y ∈ convexHull ℝ (Lock.Plate.corners (Fabric.Tines.outline T L))
  rw [axes,z,lines _ _ _ eq,Fabric.Tines.post T (L:ℝ) h p,Fabric.Tines.corners]
  exact Fabric.Tines.held T big j

theorem frame (big : (40000:ℚ) ≤ L) {sense : Sheet u h Q → Bool} (ok : Agrees sense)
    (v : Distance.Block Q) :
    ∃ T, fitsAt sense L (cell h v) T := by
  by_cases t : Bough.Mark v
  · exact ⟨_,fork_ready big ok t⟩
  exact ⟨_,mounted big sense (narrow h t)⟩

end VertexDecision.Universal.Regular
