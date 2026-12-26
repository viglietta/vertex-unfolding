import VertexDecision.UniversalSpliceMotion

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Trace.Build Ten.World Tilt
open Lock.Plate (Perimeter)
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {F : Type} {D : Board F} {flip : Weld D → Bool} {d : ℕ}
    {r : Rims flip} {a : Sound D} {L : ℚ}

structure Seating (r : Rims flip) (a : Sound D) (L : ℚ) where
  unit : ℝ
  pos : 0 < unit
  offset : F → V2
  old : ∀ i, r.old i = atCorner (offset i) unit
  core : ∀ i, ∀ p ∈ D.corners i, r.old i p ∈ convexHull ℝ (Lock.Plate.corners (r.rim i))
  size : Weld D → ℝ
  good : ∀ w, 0 < size w
  frame : Weld D → Pose
  ends : ∀ w b, ∀ x ∈ Stock.shown L 0 (.inl b),
    embed (frame w) (r.old (main flip w b) (anchor a w)) (size w) x ∈
      convexHull ℝ (Lock.Plate.corners (r.rim (main flip w b)))
  side : ∀ w j, r.side w j = embed (frame w) (r.old (main flip w false) (anchor a w))
    (size w) (real2 (Stock.sidePin L j))

namespace Seating
variable (s : Seating r a L)

def scale (s : Seating r a L) (d : ℕ) : Face D d → ℝ :=
  Sum.elim (fun _ => 1) (fun p => s.size p.1 ^ 2)

def full [Fintype F] (s : Seating r a L) (root : F) (t : D.graph.Tree)
    (c : Exclusive.Clear D.pins) (big : 40000 ≤ L) (d : ℕ) :=
  kit root a t (r.base c) big d (s.scale d)

def chart (s : Seating r a L) (X : F → Pose) (w : Weld D) (b : Bool) :=
  compose (X (main flip w b)) (s.frame w)
    (r.old (main flip w b) (anchor a w)) (s.size w)

def localPos (s : Seating r a L) (X : F → Pose) (Y : Branch D d → Pose) (w : Weld D) :
    Stock.Piece d → Pose := Sum.elim (s.chart X w) (fun i => Y (w,i))

def boardPos (s : Seating r a L) (X : F → Pose) (i : F) :=
  convert (X i) (s.offset i) s.unit

theorem body (X : F → Pose) (i : F) (p : XY) :
    s.unit • (s.boardPos X i).go (realPt p) = (X i).view (r.old i p) := by
  rw [s.old]
  exact convert_point _ _ s.pos _

theorem endPlaced (X : F → Pose) (w : Weld D) (b : Bool) (x : V2) :
    s.size w • (s.chart X w b).view x =
      (X (main flip w b)).view (embed (s.frame w)
        (r.old (main flip w b) (anchor a w)) (s.size w) x) :=
  (compose_view _ _ _ _ _ (s.good _)).symm

end Seating

end VertexDecision.Universal.Decor
