import VertexDecision.UniversalSocketEmbed
import VertexDecision.UniversalRod

noncomputable section
namespace VertexDecision.Universal.SocketBlock
open Flare Bar Bar.Node Piece Relation
open VertexDecision.Array (Parallel)
open Trace.Build (Motion)

variable {s : ℤ} {k : ℝ} {F : Type} {D : Board F} {r : Mark s k} {p : XY}
    {M : F → Motion} {l t : F}

theorem Contains.rod (c : Contains D r p) (pos : 0 < s)
    (base : D.joined (c.bank false stem) l) (top : D.joined (c.bank true stem) t) :
    Rod D (units s) l t k :=
  ⟨s,c.low pos,c.high,r,c.e stick,rfl,⟨c.station pos⟩,base,top,offset s p⟩

theorem Contains.read (c : Contains D r p) (pos : 0 < s)
    (base : D.joined (c.bank false stem) l) (top : D.joined (c.bank true stem) t)
    (h : D.rigid M) (f : Parallel (scaledM (units s) M l).go)
    (g : Parallel (scaledM (units s) M t).go) :
    let z := (scaledM (units s) M t).shift - (scaledM (units s) M l).shift
    Socket.Test z.1 z.2 k :=
  (c.rod pos base top).read h f g

theorem Contains.equation (c : Contains D r p) (pos : 0 < s)
    (base : D.joined (c.bank false stem) l) (top : D.joined (c.bank true stem) t)
    (h : D.rigid M) (f : Parallel (scaledM (units s) M l).go)
    (g : Parallel (scaledM (units s) M t).go) :
    let z := (scaledM (units s) M t).shift - (scaledM (units s) M l).shift
    |z.1| ≤ 1/10000000 → |z.2| ≤ 1/10000 → |k| ≤ 1/1000 →
    z.1^2 + (100+z.2)^2 = 10000 + k^2 := by
  intro z hx hy hk
  exact (Socket.test_iff hx hy hk).mp (c.read pos base top h f g)

theorem realizes (r : Mark s k) (p : XY) (pos : 0 < s) :
    Rod (board r p) (units s) (rack false stem) (rack true stem) k :=
  (own r p).rod pos (.refl _) (.refl _)

theorem scale_pos {b : ℤ} (hb : 0 < b) : 0 < scale b := by
  unfold scale; positivity

theorem integer (a b : ℤ) (hb : 0 < b) (p : XY) :
    Rod (board (rhombus a b hb) p) (units (scale b))
      (rack false stem) (rack true stem) (shift b a) :=
  realizes _ _ (scale_pos hb)

def fraction (a b : ℤ) (hb : 0 < b) (p : XY) : Board Piece :=
  board (rhombus (10000000*a) b hb) p

theorem quotient (a b : ℤ) : shift b (10000000*a) = (a:ℝ)/b := by
  simp [shift,mul_div_mul_left]

theorem rational (a b : ℤ) (hb : 0 < b) (p : XY) :
    Rod (fraction a b hb p) (units (scale b)) (rack false stem) (rack true stem) ((a:ℝ)/b) := by
  rw [← quotient]
  exact integer _ _ hb _

theorem fraction_read (a b : ℤ) (hb : 0 < b) {X : Piece → Motion}
    (h : (fraction a b hb p).rigid X)
    (f : ∀ up, Parallel (scaledM (units (scale b)) X (rack up stem)).go) :
    let A := scaledM (units (scale b)) X
    let z := (A (rack true stem)).shift - (A (rack false stem)).shift
    |z.1| ≤ 1/10000000 → |z.2| ≤ 1/10000 → |(a:ℝ)/b| ≤ 1/1000 →
    z.1^2 + (100+z.2)^2 = 10000 + ((a:ℝ)/b)^2 := by
  intro A z hx hy hk
  exact (Socket.test_iff hx hy hk).mp ((rational a b hb p).read h (f false) (f true))

end VertexDecision.Universal.SocketBlock
