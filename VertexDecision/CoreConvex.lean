import VertexDecision.WallSegments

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

def readTop (v : Apex A) (C : Cladding A.WallIndex sel) :
    UpperV (Belt R) A.WallIndex sel → V3 := Sum.elim (topPos v C) (fun _ => 0)

omit [Fintype K] [Fintype U] in
include m in
theorem Attached.home (j : Option A.WallIndex) :
    readTop v C (A.plan.ridge sel j) = (F j).position (δ d) (0,0) ∧
    readTop v C (A.plan.ridge sel (A.plan.succ j)) = (F j).position (δ d) (1,0) := by
  have y (j) : readTop v C (A.plan.ridge sel j) =
      realize (δ d) D.H (D.low X pos d (A.plates.mark j)) := by
    change topPos v C (Patch.corner (A.plan.foot j)) = _
    rw [on_corner]
    unfold foot Outline.low
    rw [m.low,A.plan_start]
  rw [y,y,A.ordered,A.plates.marked,Frame.position,Frame.position,Frame.home,Frame.away,
    sub_zero]
  exact ⟨rfl,rfl⟩

omit [Fintype R] [Fintype K] [Fintype U] in
include m in
theorem Attached.onpost (b : Bool) (p : A.WallIndex) (i : Bool) {j : Option A.WallIndex}
    (eq : host A.plates.special b p = j) :
    readTop v C (upperSlot sel b p (if i then 2 else 0)) =
      (F j).position (δ d) (slotPoint b i (D.rate j) h r) := by
  subst j
  change topPos v C (Patch.corner (Cap.S b p (if i then 2 else 0))) = _
  rw [on_corner,m.post]
  rfl

include g k u m

local notation "pt" => D.floorPoint X pos d

theorem Attached.transfer {j : Option A.WallIndex} {x y : V2}
    (a : spanEdge A.plates.special j (pt j j) (pt j (A.plan.succ j)) (D.rate j) h r x y) :
    Chord (W j) ((F j).position (δ d) x) ((F j).position (δ d) y) := by
  obtain ⟨z,w,l⟩ := ((g.rising k).1.positive j).strict u.positive x y
  refine ⟨_,z,w,?_⟩
  intro b e n o
  obtain ⟨c,t,rfl⟩ := (m.frame g k u j b).mp e
  apply l
  apply a _ _ (fun q => n (by rw [q])) (fun q => o (by rw [q]))
  rcases t with p|p|p|p|⟨b,q,i,k,rfl⟩
  · exact .inl p
  · exact .inr (.inl p)
  · exact .inr (.inr (.inl p))
  · exact .inr (.inr (.inr (.inl p)))
  · exact .inr (.inr (.inr (.inr ⟨_,⟨b,q,i,k,rfl⟩,rfl⟩)))

include s pr

theorem Attached.tick {j : Option A.WallIndex} {x y : UpperV (Belt R) A.WallIndex sel}
    (a : A.plan.Tick A.plates.special sel j x y) : Chord (W j) (readTop v C x) (readTop v C y) := by
  have chain (j) := g.strict s k pr j
  have lo (b p) {j} (e : host A.plates.special b p = j) :
      readTop v C (upperSlot sel b p 0) = (F j).position (δ d) (slotPoint b false (D.rate j) h r) :=
    m.onpost b p false e
  have hi (b p) {j} (e : host A.plates.special b p = j) :
      readTop v C (upperSlot sel b p 2) = (F j).position (δ d) (slotPoint b true (D.rate j) h r) :=
    m.onpost b p true e
  cases a with
  | enter b p e =>
    rw [(m.home _).1,lo b p rfl]
    exact m.transfer g k u ((chain _).first (s _) b p e)
  | gap b p =>
    rw [lo b p rfl,hi b p rfl]
    exact m.transfer g k u ((chain _).gap (s _) b)
  | bridge p e =>
    rw [hi false p (j := some p) (by simp [host]),
      lo true p (j := some p) (by simp [host,e])]
    exact m.transfer g k u ((chain _).bridge (s _))
  | exit =>
    rw [(m.home j).2,hi _ _ (host_last _ _)]
    exact m.transfer g k u ((chain _).last (s _) j)

theorem Attached.riser {j : Option A.WallIndex} {x : Vertex (Belt R) A.WallIndex sel}
    {b : A.Bottom} (e : A.plan.coreEdge A.plates.special sel order A.foundation A.tile_count
      (.inl x) (.inr b)) (a : A.plan.top A.plates.special sel j (.inl x)) :
    Chord (W j) (topPos v C x) (pos d b) := by
  obtain ⟨w,hx,rfl⟩ := e
  change Sum.inl x = A.plan.ridge sel w at hx
  rw [hx,A.plan.top_ridge] at a
  have chain := g.strict s k pr j
  have mount := (g.rising k).1.mount j
  change Chord (W j) (readTop v C (.inl x)) _
  rw [hx]
  rcases a with a|a <;> subst w
  · rw [(m.home _).1,← seats (D := D) u j _ mount.fromA]
    exact (m.transfer g k u (chain.start (s j))).symm
  · rw [(m.home _).2,← seats (D := D) u j _ mount.fromB]
    exact m.transfer g k u (chain.finish (s j))

theorem Attached.sole {j : Option A.WallIndex} {b c : A.Bottom}
    (e : b ≠ c) (p : Walls.feet A.plan.perm A.foundation.floor j b)
    (q : Walls.feet A.plan.perm A.foundation.floor j c) :
    Chord (W j) (pos d b) (pos d c) := by
  have chain := g.strict s k pr j
  have mount := (g.rising k).1.mount j
  have main (ne : A.foundation.floor j ≠ A.foundation.floor (A.plan.succ j)) :
      Chord (W j) (pos d (A.foundation.floor j)) (pos d (A.foundation.floor (A.plan.succ j))) := by
    have p := seats (D := D) u j _ mount.fromA
    have q := seats (D := D) u j _ mount.fromB
    rw [← p,← q]
    exact (m.transfer g k u (chain.base (s _) (fun t => ne
      (ground_inj u (p.symm.trans ((congrArg _ t).trans q)))))).symm
  rcases p with rfl|rfl <;> rcases q with rfl|rfl
  · exact (e rfl).elim
  · exact main e
  · exact (main e.symm).symm
  · exact (e rfl).elim

theorem Attached.wall_convex (j : Option A.WallIndex)
    (x y : CoreV (Belt R) A.WallIndex A.Bottom sel)
    (e : A.plan.coreEdge A.plates.special sel order A.foundation A.tile_count x y)
    (a : A.plan.coreUses A.plates.special sel order A.foundation A.tile_count
      (.inr (wallIndex A.plates.special sel j)) x)
    (b : A.plan.coreUses A.plates.special sel order A.foundation A.tile_count
      (.inr (wallIndex A.plates.special sel j)) y) :
    Chord (W j) (P x) (P y) := by
  rcases x with x|x <;> rcases y with y|y
  · rw [A.plan.uses_wall] at a b
    rcases A.plan.tick_rule A.plates.special sel order (standard sel) A.foundation a b e with p|p
    · exact m.tick g k u s pr p
    exact (m.tick g k u s pr p).symm
  · rw [A.plan.uses_wall] at a
    exact m.riser g k u s pr e a
  · rw [A.plan.uses_wall] at b
    exact (m.riser g k u s pr e b).symm
  · rw [A.plan.uses_ground] at a b
    exact m.sole g k u s pr e.1 a b

end VertexDecision.Cap.Pins.Parameters
