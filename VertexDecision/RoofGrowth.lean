import VertexDecision.Growth
import VertexDecision.RouteClock

namespace VertexDecision.Cap.Pins.Growth
open Scan
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {s : ℕ} (hs : 1 ≤ s)
include hs

local notation "c" => constant s
variable {r r' k k' l l' p p' : ℕ}

theorem routeRate (r0 : Growth s r r' 1) :
    Growth s (routeBudget r) (routeBudget r') 3 := by
  have a := (c 6).mul r0
  have x := a.mul (c 3)
  have z := (c 2).mul a
  exact (x.mul (z.mul a)).add (x.add (a.mul (z.add (c 2) hs)) hs) hs

theorem projectionRate (k0 : Growth s k k' 1) :
    Growth s (projectionBudget k k) (projectionBudget k' k') 4 := by
  have z := k0.add (c 1) hs
  have d := ((((c 2).mul k0).mul (((c 2).mul z).mul z)).add (z.add (c 1) hs) hs).add k0 hs
  exact ((c 200).add (k0.mul (((d.add (c 200) hs).add (c 200) hs).add (c 6) hs)) hs).add (c 3) hs

theorem localRate (r0 : Growth s r r' 1) (l0 : Growth s l l' 1) (p0 : Growth s p p' 1) :
    Growth s (localWork r l p) (localWork r' l' p') 2 := by
  have slot := ((c 3).mul (r0.add ((c 2).mul r0) hs)).add r0 hs
  have t := (((r0.add r0 hs).add ((c 5).mul l0) hs).add (c 6) hs)
  have f := (((c 8).mul t).mul (c 21)).add (c 580) hs
  have u := ((c 2).mul slot).mul (c (410+180+20))
  exact u.add (l0.mul ((f.add ((p0.add (c 1) hs).mul (c (100+20))) hs).add (c (15*(833+3))) hs)) hs

theorem roofRate (n : ℕ) (k0 : Growth s k k' 1) (r0 : Growth s r r' 1) :
    Growth s (roofBudget n s k r) (roofBudget n 1 k' r') 20 := by
  have m := fixed hs n
  have t := steps hs m
  have a := (c 5).mul (((c 2).mul t).add (c 3) hs)
  have p := projectionRate hs k0
  have z := (c 2).mul k0
  have g := r0.mul (p.add (z.add (c 20) hs) hs)
  have d := r0.mul (p.add (z.add (c 40) hs) hs)
  have l := (c 4).mul r0
  have w := l.mul (c 164)
  have j := l.mul (((c 768).mul ((c 20).mul (m.add (c 1) hs))).add (c 950) hs)
  have o := localRate hs l ((c 40).mul r0) ((c 128).mul r0)
  exact ((((((a.add g hs).add d hs).add w hs).add w hs).add j hs).add o hs).add
    ((c 83968000).mul (r0.pow 3)) hs

end VertexDecision.Cap.Pins.Growth

namespace VertexDecision.Scan
open Cap.Pins

def roofCost (n s : ℕ) :=
  routeBudget (45*s) + roofBudget n s (4*s) (45*s)

theorem roofCost_growth {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    Growth s (roofCost n s) (roofCost n 1) 20 := by
  have r := (Growth.constant s 45).mul (Growth.linear s)
  have k := (Growth.constant s 4).mul (Growth.linear s)
  exact (Growth.routeRate hs r).add (Growth.roofRate hs n k r) hs

end VertexDecision.Scan
