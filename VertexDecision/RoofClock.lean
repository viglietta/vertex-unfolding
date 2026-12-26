import VertexDecision.ProjectionMeter

namespace VertexDecision.Scan
open Cap Cap.Pins Cap.Patch Cap.Patch.Select
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000

def localWork (corners steps lines : ℕ) :=
  let slots := 3*(corners+2*corners)+corners
  let fresh := 8*(corners+corners+5*steps+6)*21
  2*slots*(410+180+20) + steps*(fresh+580+(lines+1)*(100+20)+15*(833+3))

def roofBudget (n b k r : ℕ) :=
  let m := fixedBits n b
  let N := precision m b
  let g := r*(projectionBudget k k+(2*k+20))
  let d := r*(projectionBudget k k+(2*k+40))
  5*(2*(N+1)^5+3) + g + d + 4*r*164 + 4*r*164 + 4*r*(768*(20*(m+1))+950) +
    localWork (4*r) (40*r) (128*r) + 83968000*r^3

theorem roofBudget_mono {n b k r k' r' : ℕ} (x : k ≤ k') (y : r ≤ r') :
    roofBudget n b k r ≤ roofBudget n b k' r' := by
  dsimp only [roofBudget,projectionBudget,leftBudget,localWork]
  gcongr

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    [DecidableEq U] [DecidableEq K] [DecidableEq R]
    (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (M : R → Tilt.P2) (F : U → Tilt.P2) (n b : ℕ)

def roofClock (bundle : Bundle R) {i : A.Tile} (side : Nonroot i → Fin 3) :=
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
  let z := charged m first next tilted.1.2 (h 2) (a.fixed side) lines q
  (z.1,tickCost (precision m b)+origin.2+tilted.2+bundle.fee g+bundle.fee f+
    centerWork q (20*(m+1))+localWork q.corners.length q.steps.length lines.length+z.2)

open scoped Classical

theorem roofClock_ok (C : R → Tilt.P2) {i : A.Tile} (side : Nonroot i → Fin 3) :
    let z := roofClock A r k M F n b (compile A r k C M F n b) side
    z.1 = roof A r k C M F n b side ∧
      z.2 ≤ roofBudget n b (Fintype.card K) (Fintype.card R) := by
  let m := fixedBits n b
  let S := compile A r k C M F n b
  let h := Sampling.rational (precision m b)
  let g := grid A (order k) M F (numbering r)
  let f := gridAt A (order k) M F (numbering r) (h 3)
  let a := outline A (order k) (order_all k) r
  let l := roofSet A (order k) (order_all k) r
  let N := 1500*(baseBits n b+Fintype.card R+Fintype.card U+1)
  let q := a.recipe side (g.low N S.head.H) (RoofSet.arrange l.tiles) l.tiles.unique
    ((List.finRange _).map g.index.symm) (l.ordinary side).unique
  have z := stage_work A r k C M F n b side
  have p := stages A l side
  have u := gridClock_le A (order k) M F (numbering r)
  have v := projectClock_le A (order k) M F (numbering r) (h 3)
  rw [order_size] at u v
  have w := (centerWork_le q (20*(m+1))).trans (Nat.mul_le_mul_right _ p.1)
  have y : localWork q.corners.length q.steps.length (l.check side).unique.length ≤
      localWork (4*Fintype.card R) (40*Fintype.card R) (128*Fintype.card R) := by
    have x : q.corners.length = 4*Fintype.card R :=
      (List.length_map _).trans List.length_finRange
    have j : q.steps.length ≤ 40*Fintype.card R := p.2.1
    have l0 := p.2.2
    rw [x]
    dsimp only [localWork]
    gcongr
    omega
  simp only [roofClock,sampled_eq,gridClock_eq,projectClock_eq,origin_eq,prepare_eq]
  exact ⟨z.1,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (tickCost_le _) u) v) (S.fee_bound g))
      (S.fee_bound f)) w) y) z.2⟩

end VertexDecision.Scan
