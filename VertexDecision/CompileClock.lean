import VertexDecision.LayoutClock

namespace VertexDecision.Scan
open Cap Cap.Pins Tilt DiskSection.Alg

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
variable [DecidableEq U] [DecidableEq K] [DecidableEq R]

def pairQ (a b : P2) : Q :=
  let x := Q.read a.1-Q.read b.1
  let y := Q.read a.2-Q.read b.2
  x*x+y*y

def radiusClock (u : ℕ) (C : R → P2) :=
  let y i j := pairQ (C i) (C j)
  (1+(u:ℚ)*(1+∑ i, ∑ j, (y i j).val),3+∑ i, (1+∑ j, ((y i j).cost+1)))

omit [DecidableEq R] in
theorem radiusClock_eq (u : ℕ) (C : R → P2) :
    radiusClock u C = (radius u C,3+Fintype.card R*(1+Fintype.card R*16)) := by
  have e (x y : P2) : (pairQ x y).cost = 15 := rfl
  exact Prod.ext rfl (by simp [radiusClock,e])

def gridClock (A : Pins U K R) (es : List K) (M : R → P2) (F : U → P2)
    (rank : Plates.Belt R ≃ Fin (4*Fintype.card R)) :=
  let f := projectionClock A es M F 0
  let g : Dyadic.Layout R (4*Fintype.card R) :=
    ⟨fun x => Tilt.project (f x).1,fun x => (f x).1.2.2,A.along,A.along.symm,
      fun x => A.along.symm (hop A es x),advance A es,rank⟩
  (g,∑ x, ((f x).2 + (2*es.length+20)))

omit [Fintype U] in
theorem gridClock_eq (A : Pins U K R) (es : List K) (M : R → P2) (F : U → P2)
    (rank : Plates.Belt R ≃ Fin (4*Fintype.card R)) :
    (gridClock A es M F rank).1 = grid A es M F rank := by
  simp only [gridClock,projectionClock_eq,grid]

omit [Fintype U] in
theorem gridClock_le (A : Pins U K R) (es : List K) (M : R → P2) (F : U → P2)
    (rank : Plates.Belt R ≃ Fin (4*Fintype.card R)) :
    (gridClock A es M F rank).2 ≤
      Fintype.card R*(projectionBudget (Fintype.card K) es.length+(2*es.length+20)) := by
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun x _ => Nat.add_le_add_right
    (projectionClock_le A es M F 0 x) (2*es.length+20))).trans (by simp)

def compileClock (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (C M : R → P2) (F : U → P2) (n b : ℕ) : Bundle R × ℕ :=
  let h := baseBits n b
  let c := Fintype.card U + 212*Fintype.card R - 74
  let w := radiusClock (Fintype.card U) C
  let s := Dyadic.scale h c w.1
  let N := 1500*(h+Fintype.card R+Fintype.card U+1)
  let g := gridClock A (order k) M F (numbering r)
  let y := g.1.clock N (Fintype.card R) (fixedBits n b) s.H s.ε
  (⟨s,Dyadic.tol (Jet.bits N)^3,y.1.1,y.1.2⟩,
    w.2+g.2+y.2+(5*h+Jet.bits N+Fintype.card K+100))

def compileBudget (n b u k r : ℕ) :=
  let h := baseBits n b
  let N := 1500*(h+r+u+1)
  let s := Jet.bits 0*(N+1)
  let w := 41*(2*(3*s)+4*r+3+1)
  3+r*(1+r*16)+r*(projectionBudget k k+(2*k+20))+
    Dyadic.Layout.layoutBudget (4*r) N (fixedBits n b) s w+(5*h+s+k+100)

private theorem layout_mono {m n b s w s' w' : ℕ} (x : s ≤ s') (y : w ≤ w') :
    Dyadic.Layout.layoutBudget m n b s w ≤ Dyadic.Layout.layoutBudget m n b s' w' := by
  unfold Dyadic.Layout.layoutBudget Dyadic.Layout.targetBudget Dyadic.rateBudget
    Dyadic.baseBudget Dyadic.chooseBudget
  gcongr

theorem compile_bound (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (C M : R → P2) (F : U → P2) (n b : ℕ) :
    (compileClock A r k C M F n b).2 ≤ compileBudget n b (Fintype.card U)
      (Fintype.card K) (Fintype.card R) := by
  simp only [compileClock,compileBudget,radiusClock_eq]
  have m := gridClock_le A (order k) M F (numbering r)
  rw [order_size] at m
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl m)
    ((Dyadic.Layout.clock_le _ _ _ _ _ _).trans (layout_mono (Jet.bits_linear _) ?_))) ?_
  · unfold Dyadic.weight Jet.targetCost
    gcongr
    exact Jet.bits_linear _
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (Jet.bits_linear _) _) _) _

open scoped Classical
set_option synthInstance.maxSize 16384

variable {A : Pins U K R} {task : Prop} {n b : ℕ} {C M : R → P2} {F : U → P2} {w : U → ℝ}
variable {j : A.Tile}

set_option maxHeartbeats 650000 in
theorem compileClock_eq (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K)) (sel : Nonroot j → Fin 3) :
    (compileClock A r k C M F n b).1 = compile A r k C M F n b := by
  let t := compile A r k C M F n b
  let p := t.head
  let h := baseBits n b
  let N := 1500*(h+Fintype.card R+Fintype.card U+1)
  let g := grid A (order k) M F (numbering r)
  have ok := (compile_ok data capacity r k sel).2
  have v := grid_ok A (order k) M F (order_all k) (numbering r)
  have x (i : A.Bottom) := data.position (SmallRat.zero 0) i
  have e := PricedData.tree_base (A:=A) (n:=n) capacity 0 (by decide)
  have a (u) : SmallRat2 (2*N+1) (A.view M F 0 u) :=
    (x u).1.mono (e.trans (by unfold N h;omega))
  have z := PricedData.tree_le (A:=A) (n:=n) capacity 0 (by decide)
  have d : (t.offset:ℝ) = ((2^(Jet.bits N):ℝ)⁻¹)^3 := by
    change ((Dyadic.tol (Jet.bits N)^3:ℚ):ℝ) = _
    rw [Rat.cast_pow,Dyadic.tol_cast]
  have y (u) : SmallRat2 (20*(fixedBits n b + 1)) (Dyadic.realPair (g.low N p.H u)) := by
    have q := ok.wall.low (X:=A.view M F) (pos:=A.solid M F) (d:=0)
      (fun i => (x i).1.mono z) (fun i => (x i).2.mono z) u
    change SmallRat2 _ (A.pick (A.view M F 0) (A.solid M F 0) p.H (t.offset:ℝ)
      (fun v => Dyadic.realPair (g.label N v)) u) at q
    rw [d] at q
    rw [v.low]
    exact q
  have f := Dyadic.Layout.clock_eq g v a (Fintype.card R) ok.eps y
  simp only [compileClock,radiusClock_eq,gridClock_eq]
  unfold g p t N h at f
  unfold compile at f
  dsimp only at f
  rw [f]
  rfl

end VertexDecision.Scan
