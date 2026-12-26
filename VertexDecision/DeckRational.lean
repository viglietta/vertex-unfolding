import VertexDecision.DeckInstall
import VertexDecision.DiskRational

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare

theorem mix_point {a b : V3} {t : ℝ} (u : PointQ a) (v : PointQ b) (k : ScalarQ t) :
    PointQ (mix a b t) :=
  (u.smul (.sub .one k)).add (v.smul k)

variable {p : Pattern} {a b c : V3} {z r depth : ℝ}

theorem Pattern.rational (e : Profile.Exact p) (w : p.rates = fun _ _ => 1)
    (u : PointQ a) (v : PointQ b) (x : PointQ c) (qz : ScalarQ z) (q : ScalarQ r)
    (d : ScalarQ depth) (b' : Bool) (m : Row) (i : Fin 3) :
    PointQ ((p.build a b c z b').rim p.rates depth r m i) := by
  let f := p.build a b c z b'
  obtain ⟨l,t,cu,cv,cw,cx,cy,cz⟩ := e
  have D : PointQ f.D :=
    let y := mix_point (mix_point u v l) x t
    ⟨y.1,y.2.1,qz⟩
  have U : PointQ f.U := mix_point D u cu
  have V : PointQ f.V := mix_point D v cv
  have W : PointQ (f.W r) := mix_point D x (by unfold Blueprint.wDepth; split; exact q; exact cw)
  have raw (k : Knot) : PointQ (f.raw r k) := by
    rcases k with j|n
    · rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
      · exact u
      · exact v
      exact x
    rcases (by decide : ∀ j : Row, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4) n with rfl|rfl|rfl|rfl|rfl
    · exact mix_point W U cx
    · exact U
    · exact mix_point W x (show ScalarQ (f.zDepth r) by unfold Blueprint.zDepth; split; exact q; exact cz)
    · exact V
    exact mix_point W V cy
  have rate : ScalarQ (f.clipRate r p.rates m i) := by
    rw [w]
    unfold Blueprint.clipRate
    split
    · exact q
    exact .one
  exact mix_point (raw (.inr m)) (raw (ray m i)) (rate.mul d)

end VertexDecision.Cap.Patch

namespace VertexDecision.Cap.Pins.Parameters
open Flare Plane Plates WallLine Outline Patch Separation Slice DiskSection
open scoped Classical
set_option synthInstance.maxSize 16384

variable {U K R : Type} {A : Pins U K R} [Fintype R] {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3} {δ : ℝ → ℝ}
variable {j : A.Tile} {sel : Nonroot j → Fin 3} {S : A.Design sel}
variable {h ν depth d r : ℝ} {τ : A.Lift sel} {w : U → ℝ} {ε : ℝ}

local notation "P" => D.platform X pos δ S h ν d r
local notation "F" => D.facePlan X pos δ S h ν d r τ
local notation "L" => A.plan.arranged A.plates.special sel S.order

variable (g : D.Built X pos δ w ε) (f : D.Prepared X pos S)
variable (x : A.Exact (X d) (pos d) (δ d))
variable (qh : ScalarQ h) (qν : ScalarQ ν) (qdepth : ScalarQ depth) (qr : ScalarQ r)

include g f x qh qν qr in
theorem Built.platformQ (y : Corner (Belt R) A.Tile A.WallIndex) : PointQ (P y) := by
  have low : ∀ v, PairQ (D.low X pos d v) :=
    pick_exact x g.exact.height g.exact.offset g.exact.preset
  have hub (t : Side A.Tile) : PairQ (D.centers X pos S ν d t) :=
    pair_add (f.centers.exact t.2) (pair_mul qν (pair_sub (f.centers.exact t.2) (low _)))
  have mouth (b p i) : PairQ (D.lifted X pos h r d b p i) := by
    let k := host A.plates.special b p
    let v := A.plates.mark k
    exact fitted_exact (low v) (low (A.plates.march v)) (x.2 _).2 g.exact.height
      (x.2 _).1.2.2 (slot_exact (g.exact.rate k) qh qr b i)
  have dip (b p) : PairQ (D.dips X pos S h ν d r (b,p)) :=
    pair_add (pair_mul (.sub .one qν)
      (pair_mul ScalarQ.two.inv (pair_add (mouth b p false) (mouth b p true))))
      (pair_mul qν (hub _))
  have H : ScalarQ (D.upperLine h r) := g.exact.height.add (qh.mul (.add .one qr))
  have Q (b p i) : ScalarQ (D.edgeZ h r b p i) :=
    g.exact.height.sub (slot_exact (g.exact.rate (host A.plates.special b p)) qh qr b i).2
  have point {a : V2} {z : ℝ} (l : PairQ a) (k : ScalarQ z) :
      PointQ (realize (δ d) z a) := ⟨l.1,x.1.mul l.2,k⟩
  have mid (b p i) : PointQ (realize (δ d) (D.markZ h r b p i)
      (slotPlan (D.lifted X pos h r d) (D.dips X pos S h ν d r) b p i)) := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact point (mouth b p false) (Q b p false)
    · exact point (dip b p) H
    exact point (mouth b p true) (Q b p true)
  rcases y with t|⟨k,(t|p)|p⟩
  · exact point (low t) g.exact.height
  · exact point (hub (k,t)) H
  · exact mid false p k
  exact mid true p k

include g f x qh qν qdepth qr in
theorem Built.realQ (e : A.Bank sel) (i : Fin 3) :
    PointQ (D.realPoint X pos δ S h ν depth d r τ e i) := by
  have k := g.platformQ f x qh qν qr
  rcases e with a|⟨m,c⟩
  · exact k (.inr (i,a))
  have n : ScalarQ (nudgeHeight (τ c) r) :=
    (qr.mul ((ScalarQ.nat _).add .one)).div ((ScalarQ.nat _).add .one)
  exact Pattern.rational (f.exact c) (f.equal c) (k (.inr (L c).a)) (k (.inr (L c).b))
    (k (L c).c) ((g.exact.height.add (qh.mul (.add .one qr))).add n) qr qdepth (L c).c.isLeft m i

variable [Fintype U] [Fintype K] {C : Cladding A.WallIndex sel}

include g f x qh qν qdepth qr in
theorem Deck.rational (e : D.Deck X pos δ S h ν depth d r τ C) (y) :
    Over rationals (assign (pos d) P C y) := by
  have k := g.platformQ f x qh qν qr
  suffices PointQ (assign (pos d) P C y) from this
  rcases y with (a|⟨i,b⟩)|v
  · exact k (.inl a)
  · change PointQ (topPos P C (.inr (i,b)))
    rw [topPos]
    cases read b with
    | inl a => exact k (.inr (i,a))
    | inr a =>
      rcases a with ⟨m,c⟩
      change PointQ (C.loc c (.inr (m,i)))
      rw [e.rim]
      exact g.realQ f x qh qν qdepth qr _ _
  exact (x.2 v).1

end VertexDecision.Cap.Pins.Parameters
