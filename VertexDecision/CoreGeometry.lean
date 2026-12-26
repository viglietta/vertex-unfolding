import VertexDecision.JoinedSeams
import VertexDecision.WallPairBend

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

include g k u m s z deck o test bend hit tree in
theorem Attached.bends {f l : CoreF U A.WallIndex sel} {x y : Node} (n : f ≠ l)
    (ne : x ≠ y) (p : Uses f x) (q : Uses f y) (i : Uses l x) (j : Uses l y) :
    Across (J f) (J l) ∨ Across (J l) (J f) := by
  rcases core_cases A.plates.special sel f with ⟨a,rfl⟩|⟨c,rfl⟩|⟨v,rfl⟩ <;>
    rcases core_cases A.plates.special sel l with ⟨b,rfl⟩|⟨d,rfl⟩|⟨w,rfl⟩
  · exact (different_ground (fun e => n (congrArg Sum.inl e)) ne p q i j).elim
  · exact .inr (m.wall_floor g k u bend d a ne i j p q)
  · exact (disjoint_ground w a i p).elim
  · exact .inl (m.wall_floor g k u bend c b ne p q i j)
  · exact m.wall_pair g k u bend (fun e => n (congrArg (fun a => Wall a) e)) ne p q i j
  · exact .inl (m.wall_ceiling g k u s z deck o test c w ne p q i j)
  · exact (disjoint_ground v b p i).elim
  · exact .inr (m.wall_ceiling g k u s z deck o test d v ne i j p q)
  · exact seam_top deck hit tree n ne p q i j

include g k u m s pr deck

theorem Attached.convex (inj : Function.Injective P)
    (f : CoreF U A.WallIndex sel) (x y : Node) (e : Edge x y) (a : Uses f x) (b : Uses f y) :
    ∃ l : Form, l.atPt (P x) = 0 ∧ l.atPt (P y) = 0 ∧
      ∀ z, Uses f z → z ≠ x → z ≠ y → 0 < l.atPt (P z) := by
  have go {f : CoreF U A.WallIndex sel} {x y : Node} (c : Chord (J f) (P x) (P y)) :
      ∃ l : Form, l.atPt (P x) = 0 ∧ l.atPt (P y) = 0 ∧
        ∀ z, Uses f z → z ≠ x → z ≠ y → 0 < l.atPt (P z) := by
    obtain ⟨l,p,q,t⟩ := c
    exact ⟨l,p,q,fun z h i j => t _ ⟨z,h,rfl⟩ (inj.ne i) (inj.ne j)⟩
  rcases core_cases A.plates.special sel f with ⟨p,rfl⟩|⟨j,rfl⟩|⟨t,rfl⟩
  · exact go (plate_convex u p x y e a b)
  · exact go (m.wall_convex g k u s pr j x y e a b)
  rcases x with x|x
  · rcases y with y|y
    · rw [A.plan.uses_top] at a b
      obtain ⟨l,p,q,i⟩ := deck.convex (standard sel) t x y e a b
      refine ⟨l,p,q,?_⟩
      rintro (z|z) r p q
      · rw [A.plan.uses_top] at r
        exact i z r (fun e => p (congrArg Sum.inl e)) (fun e => q (congrArg Sum.inl e))
      exact (A.plan.never_ground _ _ _ _ _ _ _ r).elim
    exact (A.plan.never_ground _ _ _ _ _ _ _ b).elim
  exact (A.plan.never_ground _ _ _ _ _ _ _ a).elim

include cl z o test bend hit tree

theorem Attached.geometry (iv : Function.Injective v) :
    A.plan.CoreGeometry A.plates.special sel order A.foundation A.tile_count P := by
  have inj := assign_inj k u z deck iv
  refine ⟨inj,A.plan.covered_core _ _ _ _ _ A.complete base_onto,
    m.planar g k u deck,m.convex g k u s pr deck inj,m.proper g k u s pr cl z deck o test,?_⟩
  intro walls a b x y n n'
  rintro ⟨x,p,rfl⟩ ⟨y,q,rfl⟩ ⟨i,t,a⟩ ⟨j,v,b⟩
  obtain rfl := inj a
  obtain rfl := inj b
  exact m.bends g k u s z deck o test bend hit tree n (fun e => n' (congrArg _ e)) p q t v

end VertexDecision.Cap.Pins.Parameters
