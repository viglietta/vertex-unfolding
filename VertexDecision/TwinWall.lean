import VertexDecision.TwinVector
import VertexDecision.WallCost

noncomputable section
namespace VertexDecision.Cap
open Flare Plane

namespace WallLine
variable {s : Seeds} {n : ℕ} {a b a' b' : V2} {x H u v α h r x' H' u' v' α' h' r' : ℝ}

theorem twinRaise (p : Twin2 s n a a') (q : Twin2 s n b b') (l : Twin s n u u')
    (m : Twin s n v v') (g : Twin s n α α') (t : Twin s n x x') (z : Twin s n H H') :
    Twin2 s (20*(n+1)) (raise a b u v α x H) (raise a' b' u' v' α' x' H') := by
  have e := (t.sub p.1).div (q.1.sub p.1)
  exact ⟨t.mono (by omega),((p.2.add (e.mul (q.2.sub p.2))).sub
    ((g.mul (q.1.sub p.1)).mul (z.sub (l.add (e.mul (m.sub l)))))).mono (by omega)⟩

theorem twinTick (p : Twin s n α α') (q : Twin s n h h') (b i : Bool) :
    Twin s (6*n+2) (tick b i α h) (tick b i α' h') := by
  have t := p.mul q
  have z := t.add (t.pow 2)
  cases b <;> cases i
  · exact t.mono (by omega)
  · exact z.mono (by omega)
  · exact ((Twin.one 0).sub z).mono (by omega)
  exact ((Twin.one 0).sub t).mono (by omega)

theorem twinSlot (p : Twin s n α α') (q : Twin s n h h') (k : Twin s n r r') (b i : Bool) :
    Twin2 s (14*n+6) (slotPoint b i α h r) (slotPoint b i α' h' r') := by
  have t := twinTick p q b i
  have o := Twin.one (s := s) 0
  exact ⟨t.mono (by omega),(q.neg.mul (o.add ((k.mul t).mul (o.sub t)))).mono (by omega)⟩

theorem twinFitted {p q t p' q' t' : V2} (h₁ : Twin2 s (20*(n+1)) p p')
    (h₂ : Twin2 s (20*(n+1)) q q') (g : Twin2 s n a a')
    (z : Twin s n H H') (w : Twin s n u u') (k : Twin2 s (14*n+6) t t') :
    Twin2 s (512*(n+1)) ((fitted p q a H u).plan t) ((fitted p' q' a' H' u').plan t') := by
  have x := h₂.sub h₁
  have y := g.sub h₁
  have rate : Twin s (300*(n+1)) (fitted p q a H u).rate (fitted p' q' a' H' u').rate :=
    (((x.1.mul y.2).sub (x.2.mul y.1)).div (x.sq.mul (z.sub w))).mono (by omega)
  have span : Twin2 s (41*(n+1)) (fitted p q a H u).span (fitted p' q' a' H' u').span :=
    x.mono (by omega)
  have speed : Twin2 s (341*(n+1)) (fitted p q a H u).speed (fitted p' q' a' H' u').speed :=
    ⟨(rate.mul span.2.neg).mono (by omega),(rate.mul span.1).mono (by omega)⟩
  exact ((h₁.add (span.smul k.1)).add (speed.smul k.2)).mono (by omega)

end WallLine

namespace Pins.Parameters
open Plates Outline WallLine
open scoped Classical

variable {U K R : Type} {A : Pins U K R} {D : A.Parameters}
variable {X : ℝ → A.Bottom → V2} {pos : ℝ → A.Bottom → V3} {h d r h' d' r' : ℝ} {n m : ℕ}
variable {s : Seeds} (c : D.Cost n) (q : ∀ b, Twin2 s n (X d b) (X d' b))
    (t : ∀ b, Twin3 s n (pos d b) (pos d' b)) (qh : Twin s n h h') (qr : Twin s n r r')

include c
include q t in
theorem Cost.twinLow (v : Belt R) : Twin2 s (20*(n+1)) (D.low X pos d v) (D.low X pos d' v) := by
  unfold Parameters.low pick
  split
  · exact twinRaise (q _) (q _) (t _).2.2 (t _).2.2 (.fixed c.offset) (.fixed (c.preset v).1)
      (.fixed c.height)
  exact (Twin2.fixed (c.preset v)).mono (by omega)

include qh qr
theorem Cost.twinEdgeZ (b : Bool) (p : A.WallIndex) (i : Bool) :
    Twin s (20*(n+1)) (D.edgeZ h r b p i) (D.edgeZ h' r' b p i) :=
  ((Twin.fixed c.height).sub
    (twinSlot (.fixed (c.rate (host A.plates.special b p))) qh qr b i).2).mono (by omega)

include q t in
theorem Cost.twinLifted (b : Bool) (p : A.WallIndex) (i : Bool) :
    Twin2 s (512*(n+1)) (D.lifted X pos h r d b p i) (D.lifted X pos h' r' d' b p i) := by
  let j := host A.plates.special b p
  let v := A.plates.mark j
  exact twinFitted (c.twinLow q t v) (c.twinLow q t (A.plates.march v)) (q _) (.fixed c.height)
    (t _).2.2 (twinSlot (.fixed (c.rate j)) qh qr b i)

end Pins.Parameters
end VertexDecision.Cap
