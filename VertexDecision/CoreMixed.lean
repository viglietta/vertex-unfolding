import VertexDecision.WallHigh
import VertexDecision.WallSeam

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

omit [Fintype K] [Fintype U] [Fintype R] in
include u in
theorem ground_inj : Function.Injective (pos d) := by
  intro x y e
  obtain ⟨p,q⟩ := u.scale x
  obtain ⟨a,b⟩ := u.scale y
  rw [e] at p q
  exact u.toDrawing.injective (Prod.ext (p.symm.trans a)
    (mul_left_cancel₀ u.positive.ne' (q.symm.trans b)))

omit [Fintype K] [Fintype U] in
include k u z deck in
theorem assign_inj (i : Function.Injective v) : Function.Injective P := by
  have ne (x b) : topPos v C x ≠ pos d b := fun e => by
    have a := (deck.above_base z x).1
    rw [e] at a
    linarith [k.tall b]
  rintro (x|x) (y|y) eq
  · exact congrArg Sum.inl (deck.distinct A.complete i eq)
  · exact (ne x y eq).elim
  · exact (ne y x eq.symm).elim
  exact congrArg Sum.inr (ground_inj u eq)

omit [Fintype K] [Fintype U] in
include k z deck in
theorem ground_roof (a : U) (f : Piece A.WallIndex sel) :
    Joint (A.baseFace (pos d) a) (Q f) := by
  intro x p q
  have cut : x.2.2 < D.H := by
    clear q
    induction p with
    | vertex t =>
      obtain ⟨b,_,rfl⟩ := t
      linarith [k.tall b]
    | between t a b _ _ l n =>
      simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
      nlinarith [mul_lt_mul_of_pos_left l (sub_pos.mpr b),mul_lt_mul_of_pos_left n a]
  exact (cut.not_ge (deck.touch_base z f q).1).elim

include g k u m s pr

theorem Attached.beyond (j : Option A.WallIndex) {x : V3}
    (p : Hull (W j) x) (q : D.H < x.2.2) :
    A.plan.beyondSide A.plates.special (D.low X pos d) (D.lifted X pos h r d) j
      (recover (δ d) x) := by
  have rise := (g.rising k).1
  unfold beyondSide startAt endAt
  rw [← rise.start,← rise.finish]
  constructor
  · have e := in_plane _ (m.zero g k u j) p
    have eq : realize (δ d) x.2.2 (recover (δ d) x) = x := by
      ext <;> simp [realize,recover,squeeze,Separation.xy,u.positive.ne']
    have y := (F j).level_move (δ d) (recover (δ d) x) x.2.2
    rw [eq,e] at y
    have t := (mul_eq_zero.mp y.symm).resolve_left u.positive.ne'
    have l := mul_pos (show 0 < (F j).angle from rise.positive j)
      (show 0 < x.2.2 - (F j).H from sub_pos.mpr q)
    linarith only [t,l]
  intro n c a b t y
  apply test_high (g.strict s k pr j) u.positive a b t _ p q
  intro pt hp
  obtain ⟨w,e,rfl⟩ := (m.frame g k u j pt).mp hp
  refine ⟨w,?_,rfl⟩
  rcases e with rfl|rfl|rfl|rfl|⟨b,p,i,a,rfl⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  exact .inr (.inr (.inr (.inr ⟨_,(s _).shifts _ _,rfl,y _ ⟨b,p,i,a,by rw [← a]; rfl⟩⟩)))

include cl z deck o test

theorem Attached.wall_roof (j : Option A.WallIndex) (f : Piece A.WallIndex sel) :
    Joint (W j) (Q f) := by
  intro x p q
  obtain ⟨a,b⟩ := deck.touch_base z f q
  rcases a.eq_or_lt with e|e
  · obtain ⟨i,hf,rfl⟩ := b e.symm
    have w : W j (v (.inl i)) := by
      rw [m.low] at p ⊢
      exact m.low_touches u cl j i p
    exact .vertex ⟨w,⟨.inl i,hf,rfl⟩⟩
  have y := deck.wall_hit z (test j) o f q (m.beyond g k u s pr j p e)
  apply common_hull _ (fun _ t a => ⟨a,t⟩) q p
  refine ⟨_,?_,fun x hx => (m.zero g k u j x hx).le⟩
  rintro _ ⟨i,hf,rfl⟩
  exact ⟨(y i hf).1,fun e => ⟨.inl i,
    (A.plan.uses_wall A.plates.special sel order A.foundation A.tile_count j i).mpr
      ((y i hf).2 e),rfl⟩⟩

end VertexDecision.Cap.Pins.Parameters
