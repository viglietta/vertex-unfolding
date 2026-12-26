import VertexDecision.CoreConvex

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

omit [Fintype K] [Fintype U] [Fintype R] in
include u in
theorem post_chord (a : R) :
    Chord (A.baseFace (pos d) (A.owner a)) (pos d (A.point a)) (pos d (A.point (A.along a))) := by
  let p := A.site (X d) a
  let q := A.site (X d) (A.along a)
  let l : Form := ⟨-(δ d)*(q.2-p.2),q.1-p.1,0,δ d*((q.2-p.2)*p.1-(q.1-p.1)*p.2)⟩
  have eval (x : R) : l.atPt (pos d (A.point x)) =
      δ d * Cell.turn p q (A.site (X d) x) := by
    simp only [l,Form.atPt,(u.scale _).1,(u.scale _).2,Cell.turn,det,Prod.fst_sub,
      Prod.snd_sub,site]
    ring
  refine ⟨l,?_,?_,?_⟩
  · rw [eval,show A.site (X d) a = p from rfl,Slice.start,mul_zero]
  · rw [eval,show A.site (X d) (A.along a) = q from rfl,Slice.finish,mul_zero]
  rintro _ ⟨_,⟨x,h,rfl⟩,rfl⟩ i j
  change 0 < l.atPt (pos d (A.point x))
  rw [eval]
  exact mul_pos u.positive (u.side a x h.symm (fun e => i (by rw [e]; rfl))
    (fun e => j (by rw [e]; rfl)))

omit [Fintype K] [Fintype U] in
theorem base_side {j : Option A.WallIndex} {a : U} {x y : A.Bottom} (ne : x ≠ y)
    (p : Walls.feet A.plan.perm A.foundation.floor j x)
    (q : Walls.feet A.plan.perm A.foundation.floor j y)
    (i : A.plates.uses a x) (l : A.plates.uses a y) :
    ∃ b, A.plates.mark j = (b,0) ∧ A.owner b = a ∧
      ((A.point b = x ∧ A.point (A.along b) = y) ∨ (A.point b = y ∧ A.point (A.along b) = x)) := by
  have feet {c} (p : Walls.feet A.plan.perm A.foundation.floor j c) :
      Walls.feet A.plates.march A.plates.ground (A.plates.mark j) c := by
    unfold Walls.feet
    rw [← A.plates.marked]
    exact p
  obtain ⟨t,f⟩ := A.plates.two ne (feet p) (feet q)
  let b := (A.plates.mark j).1
  refine ⟨b,Prod.ext rfl t,?_,?_⟩
  · apply (A.plates.support_side _).unique ⟨A.plates.seen _,A.plates.next_use _⟩
    rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨i,l⟩
    · exact ⟨l,i⟩
  · exact f.imp (fun z => ⟨z.1.symm,z.2.symm⟩) (fun z => ⟨z.2.symm,z.1.symm⟩)

include u in
theorem plate_convex (a : U) (x y : CoreV (Belt R) A.WallIndex A.Bottom sel)
    (e : A.plan.coreEdge A.plates.special sel order A.foundation A.tile_count x y)
    (i : A.plan.coreUses A.plates.special sel order A.foundation A.tile_count (.inl a) x)
    (l : A.plan.coreUses A.plates.special sel order A.foundation A.tile_count (.inl a) y) :
    Chord (J (.inl a)) (P x) (P y) := by
  rcases x with x|x
  · exact False.elim i
  rcases y with y|y
  · exact False.elim l
  obtain ⟨ne,w,p,q⟩ := e
  rw [plate]
  obtain ⟨b,_,rfl,t⟩ := base_side ne p q (a := a) i l
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact post_chord u b
  · exact (post_chord u b).symm

variable (bend : A.Folded (X d) (pos d) D.H (D.low X pos d))
include g k u m bend

theorem Attached.wall_corner {j : Option A.WallIndex} {a : U} {x y : A.Bottom} (ne : x ≠ y)
    (p : Walls.feet A.plan.perm A.foundation.floor j x)
    (q : Walls.feet A.plan.perm A.foundation.floor j y)
    (i : A.plates.uses a x) (l : A.plates.uses a y) :
    Across (W j) (A.baseFace (pos d) a) := by
  obtain ⟨b,mark,rfl,_⟩ := base_side ne p q i l
  let c := A.along (A.along b)
  have plate : A.plates.uses (A.owner b) (A.point c) :=
    ⟨c,(A.stays _).trans (A.stays b),rfl⟩
  refine ⟨_,m.zero g k u j,_,⟨_,plate,rfl⟩,?_⟩
  have eval (i : R) : ((F j).level (δ d)).atPt (pos d (A.point i)) =
      δ d * (Cell.turn (F j).p (F j).q (A.site (X d) i) +
        (F j).angle * ((pos d (A.point i)).2.2-D.H)) := by
    have eq : realize (δ d) (pos d (A.point i)).2.2 (A.site (X d) i) = pos d (A.point i) :=
      Prod.ext (u.scale _).1.symm (Prod.ext (u.scale _).2.symm rfl)
    have k := (F j).level_move (δ d) (A.site (X d) i) (pos d (A.point i)).2.2
    rw [eq] at k
    exact k
  have qb : W j (pos d (A.point b)) := by
    rw [m.actual]
    left
    exact congrArg (pos d) (congrArg A.plates.ground mark.symm)
  have a := m.zero g k u j _ qb
  rw [eval] at a ⊢
  intro e
  have first := (mul_eq_zero.mp a).resolve_left u.positive.ne'
  have last := (mul_eq_zero.mp e).resolve_left u.positive.ne'
  apply bend.base b
  have top : (F j).p = D.low X pos d (b,0) := congrArg (D.low X pos d) mark
  have fin : (F j).q = D.low X pos d (b,1) := congrArg (D.low X pos d) (congrArg A.plates.march mark)
  unfold crease
  rw [← top,← fin]
  change Cell.turn _ _ (A.site _ c) * (D.H - (pos d (A.point b)).2.2) -
    Cell.turn _ _ _ * (D.H - (pos d (A.point c)).2.2) = 0
  linear_combination (D.H - (pos d (A.point b)).2.2) * last -
    (D.H - (pos d (A.point c)).2.2) * first

theorem Attached.wall_next (j : Option A.WallIndex) : Across (W j) (W (A.plan.succ j)) := by
  let x := A.plates.march (A.plates.mark (A.plan.succ j))
  refine ⟨_,m.zero g k u j,realize (δ d) D.H (D.low X pos d x),
    (m.actual _ _).mpr (.inr (.inr (.inr (.inl rfl)))),?_⟩
  rw [Frame.level_move,show (F j).H = D.H from rfl,sub_self,mul_zero,add_zero]
  unfold x
  rw [A.ordered,A.plates.marked]
  exact mul_ne_zero u.positive.ne' (bend.join (A.plates.mark j))

end VertexDecision.Cap.Pins.Parameters
