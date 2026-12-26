import VertexDecision.Trial

namespace VertexDecision.DiskSection.Alg
open Flare DiskArms DiskMap

structure Frame where
  p : Fin 3 → P
  m : ℚ
  q : ℚ
  t : ℚ
  rank : ℚ

namespace Frame

def order (z : Frame) := sorted z.p
def hand (z : Frame) := Q.read (sign z.p z.order)
def base (z : Frame) (i : Fin 3) := read (z.p (z.order i))
def E (z : Frame) := z.hand*((z.base 1).1-(z.base 0).1)
def F (z : Frame) := z.hand*((z.base 2).1-(z.base 1).1)
def h (z : Frame) := z.E/z.F-Q.read 1
def slope (z : Frame) := ((z.base 2).2.1-(z.base 0).2.1)/(z.E+z.F)
def offset (z : Frame) := ((z.base 1).2.1-(z.base 0).2.1-z.slope*z.E)/z.E
def centerQ (z : Frame) := (Q.read 2*Q.read z.rank-Q.read z.q-Q.read 1)/(Q.read 2*Q.read z.q)
def bias (z : Frame) (j : Fin 4) := z.centerQ+Q.read j.val/(Q.read 60*Q.read z.q)
def vx (z : Frame) (i : Index) := Q.read z.m*Q.read (node i).x/Q.read 3000
def vy (z : Frame) (j : Fin 4) (i : Index) :=
  z.bias j + z.slope*z.vx i + z.offset*Q.read z.m*(Q.read (node i).y+
    Q.read (node i).rise*z.h)/Q.read 3000
def origin (z : Frame) (i : Index) := z.base (orig i)
def atLevel (p : T) (t x y : Q) (g : Q × Q) : T :=
  (p.1+t*x,p.2.1+t*y,p.2.2+t*(Q.read 1+g.1*x+g.2*y))
def panel (z : Frame) (j : Fin 4) (i : Index) (t : ℚ) :=
  atLevel (z.origin i) (Q.read t) (z.hand*z.vx i) (z.vy j i) (grad z.p)
def top (z : Frame) (j : Fin 4) (k : Fin 29) (T : ℚ) :=
  atLevel (z.base 0) (Q.read T) (Q.read 0)
    (z.bias j+Q.read k.val/(Q.read 200*Q.read z.q)) (grad z.p)

noncomputable def rim (z : Frame) := embed ∘ z.p
noncomputable def mid (z : Frame) := center z.q z.rank

structure Matches (z : Frame) (c : Chart) : Prop where
  exact : c.anchor = z.rim ∘ z.order
  scale : c.M = z.m
  drift : c.drift = z.mid
  valid : c.Valid z.q
  start : real (z.base 0) = c.O
  sign : z.hand.real = c.sign
  slope : z.slope.real = c.slope
  offset : z.offset.real = c.μ
  ratio : z.h.real = c.h
  plane : (grad z.p).1.real = c.g.1 ∧ (grad z.p).2.real = c.g.2

variable {z : Frame} {c : Chart}

theorem match_exists {g : V2} (r : Ready z.m z.q z.rim g) (big : 10000 ≤ (z.m:ℝ))
    (many : 1 ≤ (z.q:ℝ)) (bound : |z.mid| ≤ 1/2) : ∃ c, z.Matches c := by
  have ok := (eligible_iff _ _).mp (sorted_good r)
  have sg : z.hand.real = 1 ∨ z.hand.real = -1 := by
    simp only [hand,Q.reading,sign]
    split <;> simp
  obtain ⟨c,h,M,d,v,o,f,a,b,k,x,y⟩ := r.chart_at big many bound z.order z.hand.real sg ok.1 ok.2
  refine ⟨c,h,M,d,v,o.symm,b.symm,?_,?_,?_,?_⟩
  · rw [k]
    simp only [slope,Q.div,Q.add,Q.sub,E,F,Q.mul,base,read,Q.reading]
    rfl
  · rw [x]
    simp only [offset,slope,Q.div,Q.add,Q.sub,E,F,Q.mul,base,read,Q.reading]
    rfl
  · rw [a]
    simp only [Frame.h,Q.div,Q.sub,E,F,Q.mul,base,read,Q.reading,Rat.cast_one]
    rfl
  · rw [y]
    exact grad_eq r

namespace Matches

theorem origin (a : z.Matches c) (i : Index) : real (z.origin i) = c.foot i := by
  rw [c.foot_eq,a.exact]
  rfl

theorem bias (a : z.Matches c) (j : Fin 4) : (z.bias j).real = c.trial z.q j := by
  rw [Chart.trial,a.drift]
  simp [Frame.bias,centerQ,mid,center]

theorem vx (a : z.Matches c) (i : Index) : (z.vx i).real = c.vx i := by
  simp [Frame.vx,Chart.vx,a.scale]

theorem vy (a : z.Matches c) (j : Fin 4) (i : Index) :
    (z.vy j i).real = (c.vary (c.trial z.q j)).vy i := by
  simp only [Frame.vy,Q.add,Q.mul,Q.div,Q.reading,a.slope,a.offset,a.bias,a.ratio,a.vx,
    Rat.cast_intCast,Rat.cast_ofNat,Chart.vary,Chart.vy,Chart.vx,a.scale]

theorem panel (a : z.Matches c) (j : Fin 4) (i : Index) (t : ℚ) :
    real (z.panel j i t) = (c.vary (c.trial z.q j)).point t i := by
  have l := a.origin i
  have p : (c.vary (c.trial z.q j)).foot i = c.foot i := rfl
  rw [Chart.point,p,← l]
  simp only [real,Frame.panel,atLevel,Q.add,Q.mul,Q.reading,a.sign,a.vx,a.vy,a.plane.1,a.plane.2,
    Rat.cast_one]
  rfl

theorem top (a : z.Matches c) (j : Fin 4) (k : Fin 29) (T : ℚ) :
    real (z.top j k T) = (c.vary (c.trial z.q j)).candidate z.q T k := by
  rw [Chart.candidate_ray]
  have o : (c.vary (c.trial z.q j)).O = c.O := rfl
  rw [o,← a.start]
  simp only [real,Frame.top,atLevel,Q.add,Q.mul,Q.div,Q.reading,a.bias,a.plane.1,a.plane.2,
    Rat.cast_one,Rat.cast_zero,Rat.cast_natCast,Rat.cast_ofNat]
  rfl

end Matches
end Frame
end VertexDecision.DiskSection.Alg
