import VertexDecision.Growth
import VertexDecision.RecordFinish

namespace VertexDecision.Cap.Pins.Growth
open DiskSection Scan
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {s : ℕ} (hs : 1 ≤ s)
include hs

local notation "c" => constant s
variable {r r' u u' e e' d d' n n' : ℕ}

theorem prepareRate (r0 : Growth s r r' 1) (e0 : Growth s e e' 1) :
    Growth s (prepareBudget r e) (prepareBudget r' e') 3 := by
  have w := ((((c 2048).mul r0).add e0 hs).add (c 2) hs)
  have b := (c 16).mul (w.pow 2)
  have a := (((c 24).mul r0).add (c 8) hs).add (c 1) hs
  exact b.add ((((c 315).mul r0).add (c 1) hs).mul (b.add (a.pow 2) hs)) hs

theorem writeRate (r0 : Growth s r r' 1) (u0 : Growth s u u' 1) :
    Growth s (Alg.Data.writeBudget r u) (Alg.Data.writeBudget r' u') 3 := by
  have n0 := (c 6789).mul r0
  have f := u0.add ((c 12084).mul r0) hs
  have d0 := (c 212).mul r0
  have x := (((c 947).mul r0).add ((c Alg.Data.indices.length).mul d0) hs).add (c 1) hs
  have y := (f.add ((c Alg.Data.panels.length).mul d0) hs).add (c 1) hs
  have z := (c 1).add ((n0.add (c 4) hs).mul (n0.add (c 3) hs)) hs
  exact (((x.pow 2).add (y.pow 2) hs).add n0 hs).add (f.mul z) hs

theorem angleRate (d0 : Growth s d d' 1) :
    Growth s (Angle.budget d) (Angle.budget d') 6 := by
  have k := (c 3).mul ((c 3).mul ((d0.add (c 1) hs).add (c 1) hs))
  have x := ((d0.mul (d0.mul k)).add (c 1) hs).add (c 1) hs
  have y := (c 2).mul x
  have a := ((c 10).add (d0.mul ((c 1).add (d0.mul (c 488)) hs)) hs).add (c 1) hs
  have b := d0.mul (((c 19).mul d0).add (c 1) hs)
  have h := ((c 12).add (x.mul (c 47)) hs).add (x.mul x) hs
  exact (((h.add (x.mul (y.add (c 3) hs)) hs).add (y.mul y) hs).add (y.mul a) hs).add b hs

theorem depthRate (d0 : Growth s d d' 1) :
    Growth s (Alg.Network.depthBudget d d) (Alg.Network.depthBudget d' d') 5 := by
  have g := (c 2).mul d0
  have a := d0.mul ((d0.add (c 1) hs).add (g.mul (d0.add (c 8) hs)) hs)
  have b := (c 1).add (d0.mul a) hs
  exact g.mul ((((c 2).mul b).add ((c 3).mul d0) hs).add (c 10) hs)

theorem diskRate (r0 : Growth s r r' 1) (u0 : Growth s u u' 1) (n0 : Growth s n n' 21) :
    Growth s (Alg.Data.diskBound r u n) (Alg.Data.diskBound r' u' n') 22 := by
  have v := (c 6789).mul r0
  have f := u0.add ((c 12084).mul r0) hs
  have w := f.mul ((c 1).add v hs)
  have g := (c 212).mul r0
  have t := (((c 68).mul n0).add (c 160) hs).add ((g.add (c 30) hs).mul g) hs
  have a := (c 29).mul (((c 2).mul t).add (c 1) hs)
  have b := (c 200).mul ((c 800001).add ((c 13000).mul w) hs)
  have z := (c 6).mul (g.mul (a.add b hs))
  have y := ((c 174).mul g).mul (depthRate hs g)
  have p := ((g.mul (c 56)).mul (c 4)).mul (c 200)
  exact (((z.add y hs).add ((c 18).mul v) hs).add p hs).add w hs

theorem finishRate (r0 : Growth s r r' 1) (u0 : Growth s u u' 1) (e0 : Growth s e e' 1)
    (n0 : Growth s n n' 21) :
    Growth s (finishBudget r u e n) (finishBudget r' u' e' n') 22 := by
  have a := angleRate hs ((c 212).mul r0)
  have b := diskRate hs r0 u0 n0
  exact ((prepareRate hs r0 e0).add (a.add b hs) hs).add (writeRate hs r0 u0) hs

end VertexDecision.Cap.Pins.Growth

namespace VertexDecision.Scan
open Cap.Pins

def finishCost (n s : ℕ) :=
  finishBudget (45*s) (4*s) (4*s) (inputBits n (fixedBits n s) s)

theorem finishCost_growth {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    finishCost n s ≤ finishCost n 1 * s^22 :=
  Growth.finishRate hs ((Growth.constant s 45).mul (Growth.linear s))
    ((Growth.constant s 4).mul (Growth.linear s)) ((Growth.constant s 4).mul (Growth.linear s))
    (Growth.before hs n (Growth.fixed hs n))

end VertexDecision.Scan
