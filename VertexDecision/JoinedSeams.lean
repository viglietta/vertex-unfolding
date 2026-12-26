import VertexDecision.CoreFaces
import VertexDecision.WallSeam
import VertexDecision.LowBend

noncomputable section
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

include g k u m bend in
theorem Attached.wall_floor (j : Option A.WallIndex) (a : U) {x y : Node} (ne : x ≠ y)
    (p : Uses (Wall j) x) (q : Uses (Wall j) y) (i : Uses (.inl a) x) (l : Uses (.inl a) y) :
    Across (W j) (J (.inl a)) := by
  rw [plate]
  rcases x with x|x
  · exact False.elim i
  rcases y with y|y
  · exact False.elim l
  rw [A.plan.uses_ground] at p q
  exact m.wall_corner g k u bend (fun e => ne (congrArg Sum.inr e)) p q i l

include g k u m s z deck o test in
theorem Attached.wall_ceiling (j : Option A.WallIndex) (f : Piece A.WallIndex sel)
    {x y : Node} (ne : x ≠ y)
    (p : Uses (Wall j) x) (q : Uses (Wall j) y) (i : Uses (Tip f) x) (l : Uses (Tip f) y) :
    Across (W j) (J (Tip f)) := by
  rw [top_eq]
  rcases x with x|x
  case inr => exact (A.plan.never_ground _ _ _ _ _ _ _ i).elim
  rcases y with y|y
  case inr => exact (A.plan.never_ground _ _ _ _ _ _ _ l).elim
  rw [A.plan.uses_top] at i l
  rw [A.plan.uses_wall] at p q
  refine ⟨_,m.zero g k u j,deck.wall_seam z o (test j) ?_
    (fun e => ne (congrArg Sum.inl e)) i l p q⟩
  rintro a b c rfl
  exact (g.outward s k).2 a b c

include deck hit tree in
theorem seam_top {f t : Piece A.WallIndex sel} {x y : Node} (n : (Tip f) ≠ (Tip t))
    (ne : x ≠ y) (p : Uses (Tip f) x) (q : Uses (Tip f) y)
    (i : Uses (Tip t) x) (l : Uses (Tip t) y) :
    Across (J (Tip f)) (J (Tip t)) ∨ Across (J (Tip t)) (J (Tip f)) := by
  rw [top_eq,top_eq]
  rcases x with x|x
  case inr => exact (A.plan.never_ground _ _ _ _ _ _ _ i).elim
  rcases y with y|y
  case inr => exact (A.plan.never_ground _ _ _ _ _ _ _ l).elim
  rw [A.plan.uses_top] at i l p q
  exact deck.seam hit tree (fun h => n (congrArg _ h)) (fun e => ne (congrArg Sum.inl e)) p q i l

theorem disjoint_ground (f : Piece A.WallIndex sel) (a : U) {x : Node}
    (i : Uses (Tip f) x) (l : Uses (.inl a) x) : False := by
  cases x
  · exact False.elim l
  · exact A.plan.never_ground _ _ _ _ _ _ _ i

theorem different_ground {a b : U} {x y : Node} (n : a ≠ b) (ne : x ≠ y)
    (p : Uses (.inl a) x) (q : Uses (.inl a) y) (i : Uses (.inl b) x) (l : Uses (.inl b) y) :
    False := by
  rcases x with x|x
  · exact False.elim p
  rcases y with y|y
  · exact False.elim q
  exact ne (congrArg Sum.inr (A.foundation.proper a b x y n p i q l))

end VertexDecision.Cap.Pins.Parameters
