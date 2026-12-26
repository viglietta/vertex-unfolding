import VertexDecision.UniversalBlock
import VertexDecision.UniversalLatticeFocus

namespace VertexDecision.Universal.Lattice
open Flare Trace

def line (z : Slot) (i : Fin 8) (t : Build.Test) : XY :=
  if i.val < 4 then tangent z + along (skew t) (transverse z) else north

def side (z : Slot) (i : Fin 8) : XY :=
  if i.val < 4 then if i = 1 then -transverse z else transverse z
  else if i = 4 ∨ i = 6 then east else -east

theorem line_ok (z : Slot) (i : Fin 8) (t : Build.Test) :
    realPt (line z i t) = frontLine z i t := by
  have along_ok (v : XY) : realPt (along (skew t) v) = t.skew • realPt v := by
    ext <;> simp [along,realPt,skew_ok]
  by_cases x : i.val < 4
  · simp [line,frontLine,x,add_real,tangent_ok,along_ok,transverse_ok]
  simp [line,frontLine,x,north_ok]

theorem side_ok (z : Slot) (i : Fin 8) : realPt (side z i) = inward z i := by
  unfold side inward
  split_ifs <;> simp [neg_real,transverse_ok,east_ok]

theorem independent (z : Slot) (i : Fin 8) (t : Build.Test) :
    Plane.det (frontLine z i t) (inward z i) ≠ 0 := by
  unfold inward frontLine
  split_ifs <;> cases h : z.swap <;>
    simp [Plane.det,Trace.tangent,Trace.transverse,h,Slide.E,Slide.N]

def pairBlock (u : ℤ) (p q v w : XY) : Block Bool where
  first := [false]
  last := [true]
  data := {
    corners := fun b =>
      if b then [q-along (tenth u) v,q+along (tenth u) v,q+along (two u) w,p+along (arm u) w]
      else [p-along (tenth u) v,p+along (tenth u) v,p-along (two u) w,p-along (arm u) w]
    pins := []
    welds := []
  }

def panel (u : ℤ) (z : Slot) (i : Fin 8) (t : Build.Test) :=
  pairBlock u (focus u z i) (testAt u z i (side z i) t) (line z i t) (side z i)

variable {F : Type} {D : Board F} {a b : F} {u : ℤ}

theorem pair_ok {p q v w : XY} {x y : V2} (f : At u p x) (g : At u q y)
    (h : Plane.det (realPt v) (realPt w) ≠ 0)
    (e : Embedded (pairBlock u p q v w) D a b) :
    Probe D (unit u) a b x y (realPt v) (realPt w) := by
  have t := (tenth_ok u).along v
  have m := (two_ok u).along w
  refine ⟨e.port false,e.port true,y-(1/10:ℝ) • realPt v,y+(1/10:ℝ) • realPt v,
    e.port.injective.ne (by decide),⟨e.source _ (.head _),e.mark (.head _) (f.sub t),
      e.mark (.tail _ (.head _)) (f.add t),e.mark (.tail _ (.tail _ (.head _))) (f.sub m),?_⟩,
    ⟨e.target _ (.head _),e.mark (.head _) (g.sub t),e.mark (.tail _ (.head _)) (g.add t),
      e.mark (.tail _ (.tail _ (.head _))) (g.add m),?_⟩,?_⟩
  · convert mul_ne_zero (show (-2/5:ℝ) ≠ 0 by norm_num) h using 1
    simp [Plane.det]; ring
  · convert mul_ne_zero (show (2/5:ℝ) ≠ 0 by norm_num) h using 1
    simp [Plane.det]; ring
  ext <;> simp <;> ring

theorem panel_ok {z : Slot} {i : Fin 8} {t : Build.Test} (hu : 0 < u)
    (e : Embedded (panel u z i t) D a b) :
    request D (unit u) (rate u) a b z i (.check t) := by
  have h : Plane.det (realPt (line z i t)) (realPt (side z i)) ≠ 0 := by
    rw [line_ok,side_ok]
    exact independent z i t
  simpa only [request,line_ok,side_ok] using pair_ok (focus_ok u z i)
    (testAt_ok hu z i (side z i) t) h e

end VertexDecision.Universal.Lattice
