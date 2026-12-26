import VertexDecision.FrontCost

namespace VertexDecision.Trace.Build
open Cap.Pins

theorem front_growth (k : ℕ) {b : ℕ} (h : 1 ≤ b) :
    Growth b (frontBudget k b) (frontBudget k 1) 3 := by
  let c := Growth.constant b
  let v := Growth.linear b
  have g := ((c 162).mul v).add ((c 10).mul v) h
  have d := ((((c 2).mul v).mul (c patchBudget)).add
    (((c 96).mul v).mul (((c 7).mul v).add (c 2) h)) h).add
      (((c 4).mul v).mul ((c footprint).add ((c 96).mul v) h)) h
  have grid := d.add (g.mul (g.add (c 1) h)) h
  have a := (c 45).mul v
  have u := (c 4).mul v
  have x := u.mul (((c 2).mul u).add (c 3) h)
  have y := (((c 18).add ((c 2).mul a) h).add (a.mul a) h).add
    ((c k).mul (a.add (c 1) h)) h
  have z := u.add (c 1) h
  have chart := ((((c 2).mul u).mul (((c 2).mul z).mul z)).add
    (u.mul (((c 3).mul u).add (c 1) h)) h).add (x.add (a.mul y) h) h
  exact ((((v.pow 2).add (c 1) h).add (v.pow 2) h).add grid h).add chart h

end VertexDecision.Trace.Build
