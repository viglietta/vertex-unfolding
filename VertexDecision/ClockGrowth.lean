import VertexDecision.ClockLimits

namespace VertexDecision.Scan
open Cap Cap.Pins

variable {b : ℕ} (h : 1 ≤ b)
include h
local notation "c" => Growth.constant b
local notation "v" => Growth.linear b

theorem outlineGrowth :
    Growth b (outlineBudget (45*b) (4*b)) (outlineBudget (45*1) (4*1)) 3 := by
  have r := (c 45).mul v
  have k := (c 4).mul v
  have hub := ((c 1).add (r.mul (((c 2).mul k).add (c 6) h)) h).add (c 2) h
  have tok := (hub.add ((c 1).add ((c 2).mul k) h) h).add (c 20) h
  have tests := ((c 6).mul r).mul (tok.add (c 6) h)
  have wall := ((c 4).mul r).mul (c 15)
  have live := ((c 6).mul r).mul (c (3*30))
  exact (((tests.add wall h).add live h).add (r.mul (k.add (c 3) h)) h).add (c 4) h

private theorem projectionGrowth :
    Growth b (projectionBudget (4*b) (4*b)) (projectionBudget (4*1) (4*1)) 4 := by
  have k := (c 4).mul v
  have q := k.add (c 1) h
  have test := ((c 2).mul k).mul (((c 2).mul q).mul q)
  have left := (test.add (q.add (c 1) h) h).add k h
  exact ((c 200).add (k.mul (((left.add (c 200) h).add (c 200) h).add (c 6) h)) h).add (c 3) h

private theorem baseGrowth (n : ℕ) : Growth b (baseBits n b) (baseBits n 1) 4 := by
  have r := (c 45).mul v
  have u := (c 4).mul v
  have p := (((c 4).mul (((c n).add (c n) h).add (c 1) h)).add (c 2) h).mul r
  have radius := (u.add ((p.add (c 1) h).mul r) h).add (c 2) h
  exact (((c n).add (c 5) h).add radius h).add (Growth.tree h n (c 1)) h

private theorem rateGrowth {a a' n n' m m' : ℕ} (j : Growth b a a' 4)
    (f : Growth b n n' 4) (e : Growth b m m' 1) :
    Growth b (Dyadic.rateBudget a n m) (Dyadic.rateBudget a' n' m') 9 := by
  have z := ((c 2).mul f).add (c 4) h
  have root := (((((c 6).mul j).add (c 3) h).add z h).add (c 5) h).pow 2
  have price := ((root.add (c 15) h).add ((c 2).mul f) h).add (c 8) h
  have q := (e.mul (c 4)).add (c 1) h
  have tries := (q.mul q).add (c 1) h
  have bits := ((c 3).mul f).add ((c 3).mul e) h
  have test := ((bits.add (c 16) h).add (q.mul (q.mul (c 38))) h).add (c 1) h
  exact ((e.mul (price.add (c 40) h)).add (tries.mul test) h).add (e.mul (bits.add (c 24) h)) h

private theorem layoutGrowth {a a' n n' m m' s s' w w' : ℕ} (j : Growth b a a' 4)
    (f : Growth b n n' 4) (e : Growth b m m' 1) (l : Growth b s s' 4)
    (x : Growth b w w' 4) :
    Growth b (Dyadic.Layout.layoutBudget m n a s w)
      (Dyadic.Layout.layoutBudget m' n' a' s' w') 9 := by
  have bits := ((((c 2).mul f).add (c 1) h).add (((c 3).mul l).add (c 1) h) h).add (c 1) h
  have mark := (((c 7).mul l).add ((c 2).mul e) h).add (c 20) h
  have price := (((c Dyadic.rayFactor).mul (bits.pow 2)).add ((c 2).mul mark) h).add (c 100) h
  have rest := (((price.add (c 1) h).add (c 50) h).add (c 60) h).add (c 10) h
  exact (e.mul rest).add (rateGrowth h ((c 41).mul (j.add (c 1) h)) x e) h

theorem compileGrowth (n : ℕ) :
    Growth b (compileBudget n b (4*b) (4*b) (45*b))
      (compileBudget n 1 (4*1) (4*1) (45*1)) 9 := by
  have r := (c 45).mul v
  have u := (c 4).mul v
  have a := baseGrowth h n
  have N := (c 1500).mul (((a.add r h).add u h).add (c 1) h)
  have s := (c (Jet.bits 0)).mul (N.add (c 1) h)
  have w := (c 41).mul (((((c 2).mul ((c 3).mul s)).add ((c 4).mul r) h).add (c 3) h).add (c 1) h)
  have radius := (c 3).add (r.mul ((c 1).add (r.mul (c 16)) h)) h
  have grid := r.mul ((projectionGrowth h).add (((c 2).mul u).add (c 20) h) h)
  have layout := layoutGrowth h (Growth.fixed h n) N ((c 4).mul r) s w
  have extra := ((((c 5).mul a).add s h).add u h).add (c 100) h
  exact ((radius.add grid h).add layout h).add extra h

theorem initialGrowth (n : ℕ) : Growth b (initialBudget n b) (initialBudget n 1) 9 :=
  (compileGrowth h n).add (outlineGrowth h) h

end VertexDecision.Scan
