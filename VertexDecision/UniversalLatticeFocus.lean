import VertexDecision.UniversalLatticeOffsets

namespace VertexDecision.Universal.Lattice
open Flare Trace

variable {u a b : ℤ} {r s : ℝ} {p q : XY} {x y : V2}

def focus (u : ℤ) (z : Slot) (i : Fin 8) : XY :=
  grid u (along 2 (Trace.anchor (z.bring (Rail.a i))))

def east : XY := (1,0)
def north : XY := (0,1)
def tangent (z : Slot) : XY := if z.swap then north else east
def transverse (z : Slot) : XY := if z.swap then east else north
def firstTip (u : ℤ) (z : Slot) : XY := focus u z 3 + (0,square u)
def second (u : ℤ) (p : XY) : XY := p - (0,2*square u)
def hub (u : ℤ) : XY := (eight u,-square u)
def testAt (u : ℤ) (z : Slot) (i : Fin 8) (v : XY) (t : Build.Test) : XY :=
  focus u z i - along (rise u t) v

theorem focus_ok (u : ℤ) (z : Slot) (i : Fin 8) :
    At u (focus u z i) (Trace.focus z i) := by
  rw [focus,At,(grid_ok _ _).real]
  simp [realPt,along,Trace.focus,Trace.center]

theorem east_ok : realPt east = Slide.E := by simp [east,realPt,Slide.E]
theorem north_ok : realPt north = Slide.N := by simp [north,realPt,Slide.N]
theorem tangent_ok (z : Slot) : realPt (tangent z) = Trace.tangent z := by
  cases h : z.swap <;> simp [tangent,Trace.tangent,h,north_ok,east_ok]

theorem transverse_ok (z : Slot) : realPt (transverse z) = Trace.transverse z := by
  cases h : z.swap <;> simp [transverse,Trace.transverse,h,north_ok,east_ok]

theorem neg_real (p : XY) : realPt (-p) = -realPt p := by ext <;> simp [realPt]
theorem add_real (p q : XY) : realPt (p+q) = realPt p + realPt q := by ext <;> simp [realPt]

theorem firstTip_ok (hu : 0 < u) (z : Slot) :
    At u (firstTip u z) (Trace.firstTip (rate u) z) := by
  rw [firstTip,Trace.firstTip,show rate u ^ 2 • Slide.N = ((0,rate u^2):V2) by simp [Slide.N]]
  exact (focus_ok _ _ _).add ((LR.zero u).xy (square_ok hu))

theorem second_ok (hu : 0 < u) (h : At u p x) :
    At u (second u p) (Universal.second x (rate u)) := by
  have t : LR u (2*square u) (2*rate u^2) := by simpa using (square_ok hu).times 2
  have w := h.sub ((LR.zero u).xy t)
  rw [show Universal.second x (rate u) = x - ((0,2*rate u^2):V2) by
    ext <;> simp [Universal.second]; ring]
  exact w

theorem hub_ok (hu : 0 < u) : At u (hub u) (Universal.hub (rate u)) :=
  (eight_ok u).xy (square_ok hu).neg

theorem testAt_ok (hu : 0 < u) (z : Slot) (i : Fin 8) (v : XY) (t : Build.Test) :
    At u (testAt u z i v t) (Trace.focus z i - t.rise (rate u^4) • realPt v) :=
  (focus_ok _ _ _).sub ((rise_ok hu t).along v)

theorem middle_ok (hu : 0 < u) (z : Slot) :
    At u (focus u z 1-firstTip u z) (Trace.middleTest (rate u) z) :=
  (focus_ok _ _ _).sub (firstTip_ok hu z)

theorem barPoint (h : At u p x) (v : XY) :
    At u (Bar.point (Bar.scale (u^4)) p v) (x + Bar.localPoint v) := by
  rw [At,smul_add,← h.real]
  ext <;> simp [Bar.point,Bar.localPoint,realPt,unit,Bar.units] <;> ring

end VertexDecision.Universal.Lattice

