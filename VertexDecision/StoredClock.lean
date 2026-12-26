import VertexDecision.StoredRoof
import VertexDecision.TimedFabrication

namespace VertexDecision.Scan
open Cap Cap.Pins Cap.Patch Cap.Patch.Select
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 460000

def recordBudget (a : ℕ) := RoofBook.total (8*a) (40*a) (128*a)

theorem recordBudget_mono {r r' : ℕ} (h : r ≤ r') : recordBudget r ≤ recordBudget r' :=
  RoofBook.total_mono (by gcongr) (by gcongr) (by gcongr)

local notation "c" => Growth.constant

theorem record_growth {b : ℕ} (h : 1 ≤ b) :
    Growth b (recordBudget (45*b)) (recordBudget (45*1)) 3 := by
  have r := (c b 45).mul (Growth.linear b)
  have s := (c b 40).mul r
  have u := (c b 8).mul r
  have l := (c b 128).mul r
  have n := l.add (c b 1) h
  have k := s.add (c b 122) h
  have cut := (c b 1).add (s.mul ((c b 400).mul ((u.add ((c b 5).mul s) h).pow 2))) h
  have t := l.mul (((s.add k h).add (c b 8) h))
  have x := n.mul ((k.add (c b 8) h).add (l.mul (c b 111)) h)
  have charge := ((((c b 10).add s h).add t h).add x h)
  have grid := (c b 1).add (s.mul charge) h
  have reads := ((c b 2).mul s).add (c b 857) h
  have index := (c b 1).add ((s.mul (c b 15)).mul (reads.add (c b 3) h)) h
  have labels := ((c b 20).mul s).add (c b 1) h
  exact (((cut.add grid h).add index h).add labels h)

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    [DecidableEq U] [DecidableEq K] [DecidableEq R]
    (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (M : R → Tilt.P2) (F : U → Tilt.P2) (n b : ℕ)

def storedClock (bundle : Bundle R) {i : A.Tile} (side : Nonroot i → Fin 3) :=
  let es := order k
  let names := numbering r
  let l := roofSet A es (order_all k) r
  let a := outline A es (order_all k) r
  let lines := (l.check side).unique
  let m := fixedBits n b
  let h := sampled (precision m b)
  let origin := gridClock A es M F names
  let tilted := projectClock A es M F names (h 3)
  let g := origin.1
  let f := tilted.1.1
  let q := a.recipe side (bundle.origin g) (RoofSet.arrange l.tiles) l.tiles.unique
    ((List.finRange _).map g.index.symm) (l.ordinary side).unique
  let first := bundle.prepare g (h 0) (h 1) 0 0 q.base a.key
  let next := bundle.prepare f (h 0) (h 1) (Tilt.scale (h 3)) (h 4) q.base a.key
  let z := stored m first next tilted.1.2 (h 2) (a.fixed side) lines q
  (z.1,tickCost (precision m b)+origin.2+tilted.2+bundle.fee g+bundle.fee f+
    centerWork q (20*(m+1))+localWork q.corners.length q.steps.length lines.length+z.2)


open scoped Classical

theorem storedClock_agrees (bundle : Bundle R) {i : A.Tile} (side : Nonroot i → Fin 3) :
    let x := storedClock A r k M F n b bundle side
    let y := roofClock A r k M F n b bundle side
    x.1 = y.1 ∧ x.2 ≤ y.2 + recordBudget (Fintype.card R) := by
  let es := order k
  let names := numbering r
  let l := roofSet A es (order_all k) r
  let a := outline A es (order_all k) r
  let lines := (l.check side).unique
  let m := fixedBits n b
  let h := sampled (precision m b)
  let origin := gridClock A es M F names
  let tilted := projectClock A es M F names (h 3)
  let g := origin.1
  let f := tilted.1.1
  let q := a.recipe side (bundle.origin g) (RoofSet.arrange l.tiles) l.tiles.unique
    ((List.finRange _).map g.index.symm) (l.ordinary side).unique
  let first := bundle.prepare g (h 0) (h 1) 0 0 q.base a.key
  let next := bundle.prepare f (h 0) (h 1) (Tilt.scale (h 3)) (h 4) q.base a.key
  have p := stages A l side
  have w := stored_ok m first next tilted.1.2 (h 2) (a.fixed side) lines q
    (List.nodup_dedup _) (fun j => List.mem_dedup.mpr ((l.ordinary side).all j))
  have t := charged_ok m first next tilted.1.2 (h 2) (a.fixed side) lines q
  have c0 : q.corners.length = 4*Fintype.card R :=
    (List.length_map _).trans List.length_finRange
  have u0 : q.tiles.length+q.corners.length ≤ 8*Fintype.card R := by
    change l.tiles.unique.length+q.corners.length ≤ _
    omega
  have r0 : lines.length ≤ 128*Fintype.card R := le_trans (Nat.le_succ _) p.2.2
  have y0 := w.2.trans (RoofBook.total_mono u0 p.2.1 r0)
  exact ⟨w.1.trans t.1.symm,Nat.add_le_add (Nat.le_add_right _ _) y0⟩

theorem storedClock_ok (C : R → Tilt.P2) {i : A.Tile} (side : Nonroot i → Fin 3) :
    let x := storedClock A r k M F n b (compile A r k C M F n b) side
    x.1 = roof A r k C M F n b side ∧
    x.2 ≤ roofBudget n b (Fintype.card K) (Fintype.card R) + recordBudget (Fintype.card R) := by
  have p := storedClock_agrees A r k M F n b (compile A r k C M F n b) side
  have z := roofClock_ok A r k M F n b C side
  exact ⟨p.1.trans z.1,p.2.trans (Nat.add_le_add_right z.2 _)⟩

end VertexDecision.Scan
