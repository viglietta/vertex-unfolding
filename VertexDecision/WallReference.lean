import VertexDecision.CoreComplete
import VertexDecision.FrameTrace

noncomputable section
namespace VertexDecision.Slice
open Flare Plane
open Flare.Sections (Form)

theorem positive_hull {x : V3} {S : Set V3} (f : Form)
    (p : ∀ a ∈ S, 0 < f.atPt a) (k : Hull (· ∈ S) x) : 0 < f.atPt x := by
  induction k with
  | vertex u => exact p _ u
  | between _ a b _ _ u v =>
    rw [affine]
    exact add_pos (mul_pos (sub_pos.mpr b) u) (mul_pos a v)

theorem height_hull {x : V3} {S : Set V3} {H : ℝ}
    (p : ∀ a ∈ S, a.2.2 = H) (k : Hull (· ∈ S) x) : x.2.2 = H := by
  induction k with
  | vertex u => exact p _ u
  | between _ a b _ _ u v =>
    simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,u,v]
    ring

theorem Outside.mix {a b x y : V2} {M : Set V2} {t : ℝ} (u : Outside a b M x)
    (v : Outside a b M y) (p : 0 < t) (q : t < 1) : Outside a b M ((1-t) • x + t • y) := by
  have m := sub_pos.mpr q
  constructor
  · rw [through a b _ _ _ _ (sub_add_cancel _ _)]
    exact add_neg (mul_neg_of_pos_of_neg m u.side) (mul_neg_of_pos_of_neg p v.side)
  intro n c h k e f
  have l := linear n c x y (1-t) t (sub_add_cancel _ _)
  apply sub_pos.mp
  dsimp only at l
  rw [l]
  exact add_pos (mul_pos m (sub_pos.mpr (u.test n c h k e f)))
    (mul_pos p (sub_pos.mpr (v.test n c h k e f)))

end VertexDecision.Slice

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
open Separation
variable {hub : Side A.Tile → V2} {N : Bool × A.WallIndex → V2} {Z : ℝ}

variable (g : D.Built X pos δ w ε) (k : D.Aligned X pos ε d)
variable (u : A.Upright (X d) (pos d) (δ d) w)
variable (m : D.Attached X pos δ h 0 d v)
variable (s : ∀ j, Small (D.rate j) h 0)
variable (cl : A.Cluster (D.yard X pos h 0 d))
variable (z : Levels v C D.H Z) (deck : A.plan.Decked A.plates.special sel order v C)
variable (o : A.plan.Overlay A.plates.special (D.low X pos d) hub (D.lifted X pos h 0 d) N (δ d) v)
variable (test : ∀ j, A.plan.WallTest A.plates.special sel v j ((D.frame X pos d j).level (δ d)))
local notation "F" => D.frame X pos d
local notation "W" => faceWall order (pos d) v C
local notation "Q" => A.plan.roofFace A.plates.special sel order v C
local notation "J" => joined order (pos d) v C
local notation "P" => assign (pos d) v C
local notation "Y" => D.yard X pos h 0 d
local notation "Lvl" => D.H + h
local notation "Hat" => fun j => Separation.High (D.H+h) (Set.ofPred (W j))
local notation "SideAt" => A.plan.beyondSide A.plates.special (D.low X pos d) (D.lifted X pos h 0 d)
set_option maxHeartbeats 700000

include g k u m s

theorem Attached.on_high (j : Option A.WallIndex) {x : V3}
    (t : Hull (· ∈ Hat j) x) : SideAt j (recover (δ d) x) := by
  induction t with
  | vertex a =>
    obtain ⟨w,y⟩ := a
    have p := (s j).rise
    rcases (m.actual j _).mp w with rfl|rfl|rfl|rfl|⟨b,pp,i,e,rfl⟩
    · linarith [k.tall (A.foundation.floor j)]
    · linarith [k.tall (A.foundation.floor (A.plan.succ j))]
    · change D.H = D.H+h at y
      linarith
    · change D.H = D.H+h at y
      linarith
    subst j
    let j := host A.plates.special b pp
    have eq : recover (δ d) (D.post X pos δ h 0 d j b i) = D.lifted X pos h 0 d b pp i :=
      unsqueeze u.positive _
    rw [eq]
    exact ⟨(g.outward s k).2 _ _ _,fun _ _ _ _ _ f => f _ ⟨b,pp,i,rfl,rfl⟩⟩
  | between _ p q _ _ a b =>
    rw [recover_mix]
    exact a.mix b p q

include o

theorem Attached.at_carrier (j : Option A.WallIndex) {x : V3} {S : Set V3}
    {I : Set (Corner (Belt R) A.Tile A.WallIndex)} (a : Patch.Cover v I S)
    (c : A.plan.carrier A.plates.special I)
    (f : Hull (· ∈ Hat j) x) (b : Hull (· ∈ S) x) :
    A.plan.onStreet A.plates.special j I := by
  have t := a.project b
  rw [o.projection] at t
  exact o.court.forced o.streets c (m.on_high g k u s j f) (recover_hull o.positive t)

include test

theorem Attached.at_old (j : Option A.WallIndex) (e : Old A.Tile A.WallIndex)
    {x : V3} (f : Hull (· ∈ Hat j) x) (b : Hull (· ∈ v '' hole (Belt R) e) x)
    (area : orient (v (.inr (0,e))) (v (.inr (1,e))) (v (.inr (2,e))) ≠ 0) :
    ∃ b p, host A.plates.special b p = j ∧ e = (if b then Cap.second p else Cap.first p) := by
  have a : Patch.Span v (hole (Belt R) e) := ⟨_,_,_,rfl,area⟩
  have lane := m.at_carrier g k u s o j a.cover (A.plan.hole_carrier _ e) f b
  have zero := in_plane _ (m.zero g k u j)
    (Hull.mono (fun _ y => y.1) f)
  by_contra! n
  have pos : 0 < ((F j).level (δ d)).atPt x := by
    apply positive_hull _ _ b
    rintro _ ⟨a,t,rfl⟩
    obtain ⟨p,y⟩ := (test j).side lane t
    refine p.lt_of_ne fun eq => ?_
    have high : ∃ i, a = .inr (i,e) := by
      rcases t with rfl|rfl|rfl <;> exact ⟨_,rfl⟩
    obtain ⟨i,rfl⟩ := high
    rcases y eq.symm with s|s|⟨b,r,w,h,_,z⟩
    · cases retain_inj sel s
    · cases retain_inj sel s
    exact n b r h (Prod.mk.inj (Sum.inr.inj (retain_inj sel z))).2
  exact pos.ne' zero

end VertexDecision.Cap.Pins.Parameters
