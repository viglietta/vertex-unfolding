import VertexDecision.SepProbe
import VertexDecision.JetAlgebra
import VertexDecision.LowBend

noncomputable section
namespace VertexDecision.Jet
open Flare Plane SmallRoot Slice Cap.Pins

def inc (k : ℕ) := addCost k k
def cross (k : ℕ) := inc (pair k)
def tax (n k e : ℕ) := loss n k e+1

theorem rising (k : ℕ) : k ≤ inc k := by unfold inc addCost prodCost;dsimp;omega
theorem positive (k : ℕ) : 1 ≤ inc k := by unfold inc addCost;dsimp;omega

def Ray (n k e : ℕ) (t : ℝ) (f : ℝ → V2) (x : V2) : Prop :=
  Lin n k e t (fun u => (f u).1) x.1 ∧ Lin n k e t (fun u => (f u).2) x.2

variable {n k l e d : ℕ} {x y z a b c : V2} {t u : ℝ} {f g v h : ℝ → V2}

theorem Ray.fixed (s : SmallRat2 n a) (p : 0 < t) (r : 1 ≤ k) :
    Ray n k e t (fun _ => a) a :=
  ⟨Lin.const (s.1.toRoot.mono le_rfl r) p,Lin.const (s.2.toRoot.mono le_rfl r) p⟩

theorem Ray.sub (a : Ray n k e t f x) (b : Ray n k e t g y) :
    Ray n (inc k) (e+1) t (fun u => f u - g u) (x-y) := ⟨a.1.sub b.1,a.2.sub b.2⟩

theorem Ray.up (a : Ray n k e t f x) (p : 0 < t) :
    Ray n (inc k) (e+1) t f x :=
  ⟨a.1.mono p (rising k) (Nat.le_succ e),a.2.mono p (rising k) (Nat.le_succ e)⟩

theorem Ray.tryLine (a : Ray n k e t f x) (b : Ray n k e t g y) (p : 0 < t) (r : Bool) :
    Ray n (inc k) (e+1) t (fun u => candidate (f u) (g u) r) (candidate x y r) := by
  cases r
  · exact a.up p
  exact ⟨b.2.sub a.2,a.1.sub b.1⟩

theorem Ray.dot (a : Ray n k e t f x) (b : Ray n k e t g y) (p : 0 < t) (s : t ≤ 1) :
    Quad n (cross k) (tax n k e) t (fun u => dot2 (f u) (g u)) (dot2 x y) :=
  (a.1.mul b.1 p s).add (a.2.mul b.2 p s)

theorem Ray.det (a : Ray n k e t f x) (b : Ray n k e t g y) (p : 0 < t) (s : t ≤ 1) :
    Quad n (cross k) (tax n k e) t (fun u => Plane.det (f u) (g u)) (Plane.det x y) :=
  (a.1.mul b.2 p s).sub (a.2.mul b.1 p s)

theorem Ray.turn (a : Ray n k e t f x) (b : Ray n k e t g y) (c : Ray n k e t v z)
    (p : 0 < t) (s : t ≤ 1) :
    Quad n (cross (inc k)) (tax n (inc k) (e+1)) t
      (fun u => Cell.turn (f u) (g u) (v u)) (Cell.turn x y z) :=
  (b.sub a).det (c.sub a) p s

def testA (k : ℕ) := cross (inc (inc k))
def testB (k : ℕ) := cross (inc k)
def testC (k : ℕ) := inc (testB k)
def testD (k : ℕ) := inc (prodCost (testB k) 1)
def testE (k : ℕ) := inc (prodCost (inc k) 1)

structure Fine (n k e : ℕ) (t : ℝ) : Prop where
  probe : Early n (testA k) (tax n (inc (inc k)) (e+1+1)) t
  orient : Early n (testB k) (tax n (inc k) (e+1)) t
  near : Early n (testC k) (tax n (inc k) (e+1)+1) t
  fold : Early n (testD k) (budget n 1+tax n (inc k) (e+1)+1) t
  trim : Early n (testE k) (budget n 1+(e+1)+1) t

variable (j : Fine n k e t) (p : 0 < u) (s : u ≤ t)
include j p s

theorem Fine.turn (a : Ray n k e t f x) (b : Ray n k e t g y) (c : Ray n k e t v z)
    (w : 0 < Cell.turn (f u) (g u) (v u)) : 0 < Cell.turn x y z :=
  (a.turn b c j.orient.pos j.orient.small).sign j.orient p s w

theorem Fine.strict {I : Type} [Finite I] {Y : ℝ → I → V2} {Z : I → V2} {S T : Set I}
    (r : ∀ i, Ray n k e t (fun u => Y u i) (Z i)) (q : Strict (Y u) S T) : Strict Z S T := by
  apply q.transfer
  intro a b c d k v w m
  have pp := j.probe.pos
  have z := ((r a).sub (r b)).tryLine ((r c).sub (r d)) pp k
  exact (z.dot (((r v).sub (r w)).up pp) pp j.probe.small).sign j.probe p s m

theorem Fine.radius (a : Ray n k e t f x) (b : Ray n k e t g y) {r : ℝ} (c : SmallRat n r)
    (w : sq2 (f u - g u) < r) : sq2 (x-y) < r := by
  have h := (a.sub b).dot (a.sub b) j.probe.pos j.probe.small
  have qr : SmallRoot n (testB k) r := c.toRoot.mono le_rfl (positive _)
  exact sub_pos.mp (((Quad.const qr j.probe.pos).sub h).sign j.near p s (sub_pos.mpr w))

theorem Fine.crease (a : Ray n k e t f x) (b : Ray n k e t g y)
    {i l H : ℝ} (c : SmallRat2 n z) (w : SmallRat2 n y') (kp : 1 ≤ k)
    (r : SmallRat n (H-i)) (m : SmallRat n (H-l))
    (h : Cap.Pins.crease (f u) (g u) z y' i l H ≠ 0) : Cap.Pins.crease x y z y' i l H ≠ 0 := by
  have E := j.orient
  have r₁ := a.turn b (Ray.fixed w E.pos kp) E.pos E.small
  have r₂ := a.turn b (Ray.fixed c E.pos kp) E.pos E.small
  exact ((r₁.scale r.toRoot).sub (r₂.scale m.toRoot)).ne j.fold p s h

theorem Fine.trimmed (a : Ray n k e t f x) (b : Ray n k e t g y)
    (r : SmallRat n z.1) (m : SmallRat n (c.1-z.1)) (kp : 1 ≤ k)
    (h : Cap.WallLine.Trim z c (f u) (g u)) : Cap.WallLine.Trim z c x y := by
  have h₁ := Lin.const (r.toRoot.mono le_rfl kp) j.trim.pos (e := e)
  have i := (a.1.sub h₁).scale m.toRoot.inv
  have l := (b.1.sub h₁).scale m.toRoot.inv
  have k' : 1 ≤ prodCost (inc k) 1 := by unfold prodCost;omega
  have one := Lin.const (SmallRoot.one (n := n) k') j.trim.pos (e := budget n 1+(e+1))
  have zero := Lin.const (SmallRoot.zero (n := n) k') j.trim.pos (e := budget n 1+(e+1))
  unfold Cap.WallLine.Trim Cap.WallLine.phase at h ⊢
  simp only [div_eq_mul_inv] at h ⊢
  exact ⟨sub_pos.mp ((i.sub zero).quad.sign j.trim p s (sub_pos.mpr h.1)),
    sub_pos.mp ((l.sub i).quad.sign j.trim p s (sub_pos.mpr h.2.1)),
    sub_pos.mp ((one.sub l).quad.sign j.trim p s (sub_pos.mpr h.2.2))⟩

end VertexDecision.Jet
