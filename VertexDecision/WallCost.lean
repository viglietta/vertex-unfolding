import VertexDecision.VectorCost
import VertexDecision.PeakPosition

noncomputable section
namespace VertexDecision.Cap
open Flare Plane

namespace WallLine
variable {n : ℕ} {a b : V2} {x H u v α h r : ℝ}

theorem raise_cost (p : SmallRat2 n a) (q : SmallRat2 n b) (l : SmallRat n u)
    (m : SmallRat n v) (s : SmallRat n α) (t : SmallRat n x) (z : SmallRat n H) :
    SmallRat2 (20*(n+1)) (raise a b u v α x H) := by
  have e := (t.sub p.1).div (q.1.sub p.1)
  exact ⟨t.mono (by omega),((p.2.add (e.mul (q.2.sub p.2))).sub
    ((s.mul (q.1.sub p.1)).mul (z.sub (l.add (e.mul (m.sub l)))))).mono (by omega)⟩

theorem tick_cost (p : SmallRat n α) (q : SmallRat n h) (b i : Bool) :
    SmallRat (6*n+2) (tick b i α h) := by
  have t := p.mul q
  have s := t.add (t.pow 2)
  cases b <;> cases i
  · exact t.mono (by omega)
  · exact s.mono (by omega)
  · exact ((SmallRat.one 0).sub s).mono (by omega)
  exact ((SmallRat.one 0).sub t).mono (by omega)

theorem slot_cost (p : SmallRat n α) (q : SmallRat n h) (k : SmallRat n r) (b i : Bool) :
    SmallRat2 (14*n+6) (slotPoint b i α h r) := by
  have t := tick_cost p q b i
  have o := SmallRat.one 0
  exact ⟨t.mono (by omega),(q.neg.mul (o.add ((k.mul t).mul (o.sub t)))).mono (by omega)⟩

theorem fitted_cost {p q t : V2} (h₁ : SmallRat2 (20*(n+1)) p)
    (h₂ : SmallRat2 (20*(n+1)) q) (s : SmallRat2 n a)
    (z : SmallRat n H) (w : SmallRat n u) (g : SmallRat2 (14*n+6) t) :
    SmallRat2 (512*(n+1)) ((fitted p q a H u).plan t) := by
  have x := h₂.sub h₁
  have y := s.sub h₁
  have rate : SmallRat (300*(n+1)) (fitted p q a H u).rate :=
    (((x.1.mul y.2).sub (x.2.mul y.1)).div (x.sq.mul (z.sub w))).mono (by omega)
  have span : SmallRat2 (41*(n+1)) (fitted p q a H u).span := x.mono (by omega)
  have speed : SmallRat2 (341*(n+1)) (fitted p q a H u).speed :=
    ⟨(rate.mul span.2.neg).mono (by omega),(rate.mul span.1).mono (by omega)⟩
  exact ((h₁.add (span.smul g.1)).add (speed.smul g.2)).mono (by omega)

end WallLine

namespace Pins.Parameters
open Plates Outline WallLine
open scoped Classical

variable {U K R : Type} {A : Pins U K R} {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3} {h d r : ℝ} {n m : ℕ}

structure Cost (D : A.Parameters) (n : ℕ) : Prop where
  height : SmallRat n D.H
  offset : SmallRat n D.slope
  preset : ∀ v, SmallRat2 n (D.target v)
  rate : ∀ j, SmallRat n (D.rate j)

variable (c : D.Cost n) (q : ∀ b, SmallRat2 n (X d b)) (t : ∀ b, SmallRat3 n (pos d b))
variable (qh : SmallRat n h) (qr : SmallRat n r)

include c

theorem Cost.mono (h : n ≤ m) : D.Cost m :=
  ⟨c.height.mono h,c.offset.mono h,fun v => (c.preset v).mono h,fun j => (c.rate j).mono h⟩

theorem Cost.exact : D.Exact :=
  ⟨c.height.toRat,c.offset.toRat,fun v => ⟨(c.preset v).1.toRat,(c.preset v).2.toRat⟩,
    fun j => (c.rate j).toRat⟩

include q t in
theorem Cost.low (v : Belt R) : SmallRat2 (20*(n+1)) (D.low X pos d v) := by
  unfold Parameters.low pick
  split
  · exact raise_cost (q _) (q _) (t _).2.2 (t _).2.2 c.offset (c.preset v).1 c.height
  exact (c.preset v).mono (by omega)

include qh qr

theorem Cost.edgeZ (b : Bool) (p : A.WallIndex) (i : Bool) :
    SmallRat (20*(n+1)) (D.edgeZ h r b p i) :=
  (c.height.sub (slot_cost (c.rate (host A.plates.special b p)) qh qr b i).2).mono (by omega)

include q t in
theorem Cost.lifted (b : Bool) (p : A.WallIndex) (i : Bool) :
    SmallRat2 (512*(n+1)) (D.lifted X pos h r d b p i) := by
  let j := host A.plates.special b p
  let v := A.plates.mark j
  exact fitted_cost (c.low q t v) (c.low q t (A.plates.march v)) (q _) c.height
    (t _).2.2 (slot_cost (c.rate j) qh qr b i)

end Pins.Parameters
end VertexDecision.Cap
