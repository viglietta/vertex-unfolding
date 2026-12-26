import VertexDecision.PaintWidth
import VertexDecision.SearchWidth
import VertexDecision.TimedFabrication

namespace VertexDecision.Scan
open Cap Cap.Pins Cap.Patch Cap.Patch.Select
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    [DecidableEq U] [DecidableEq K] [DecidableEq R]
    (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))
    (M : R → Tilt.P2) (F : U → Tilt.P2) (n b : ℕ)

def roofBitsAt (n b : ℕ) := 833*(inputBits n (fixedBits n b) b + 16)
theorem roofBitsAt_growth {b : ℕ} (h : 1 ≤ b) (n : ℕ) :
    Growth b (roofBitsAt n b) (roofBitsAt n 1) 21 :=
  (Growth.constant b 833).mul ((Growth.before h n (Growth.fixed h n)).add (Growth.constant b 16) h)

open Tilt in
theorem roofBitsAt_mono {n b n' b' : ℕ} (a : n ≤ n') (c : b ≤ b') :
    roofBitsAt n b ≤ roofBitsAt n' b' := by
  have e := fixedBits_mono a c
  unfold roofBitsAt inputBits Parameters.roofBits fieldBits treeBits placeBits
    layoutBits Tilt.planBits frameBits parameterBits precision stageBits
  gcongr

def RoofWidth (bundle : Bundle R) {i : A.Tile} (side : Nonroot i → Fin 3) : Prop :=
  let es := order k
  let names := numbering r
  let l := roofSet A es (order_all k) r
  let a := outline A es (order_all k) r
  let lines := (l.check side).unique
  let m := fixedBits n b
  let h := sampled (precision m b)
  let g := (gridClock A es M F names).1
  let f := (projectClock A es M F names (h 3)).1.1
  let q := a.recipe side (bundle.origin g) (RoofSet.arrange l.tiles) l.tiles.unique
    ((List.finRange _).map g.index.symm) (l.ordinary side).unique
  let first := bundle.prepare g (h 0) (h 1) 0 0 q.base a.key
  let next := bundle.prepare f (h 0) (h 1) (Tilt.scale (h 3)) (h 4) q.base a.key
  (∀ i ≤ 4, (Meter.tick (precision m b) i).peak ≤ 2^(roofBitsAt n b)) ∧
  TraceSize q first next (a.fixed side) (20*(m+1)) (lines.length+1) (h 2) (inputBits n m b)

open scoped Classical
variable {A M F n b} {C : R → Tilt.P2} {task : Prop} {w : U → ℝ}

theorem roofWidth (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    {i : A.Tile} (side : Nonroot i → Fin 3) :
    RoofWidth A r k M F n b (compileClock A r k C M F n b).1 side := by
  let J := 1500*(baseBits n b+Fintype.card R+Fintype.card U+1)
  let a := (compile A r k C M F n b).head
  let N := precision (fixedBits n b) b
  let d := Sampling.rational N 3
  let l := roofSet A (order k) (order_all k) r
  have z := compile_ok data capacity r k side
  dsimp only at z
  have y := compile_eq A M F r k C n b
  dsimp only at y
  rw [y] at z
  have t := gridAt_ok A (order k) M F (order_all k) (numbering r) d
  have val : (d:ℝ) = Sampling.tick N 3 := Sampling.real _ _
  rw [val] at t
  rw [compileClock_eq data capacity r k side]
  simp only [RoofWidth,sampled_eq,gridClock_eq,projectClock_eq,origin_eq,prepare_eq]
  constructor
  · intro i h
    have hi : parameterBits (fixedBits n b) b ≤ inputBits n (fixedBits n b) b := by
      unfold inputBits Parameters.roofBits fieldBits
      omega
    exact tick_peak hi h
  exact paint_width data capacity
    (grid_ok A (order k) M F (order_all k) (numbering r)) t J a z.1 z.2
    (fits A (order k) (order_all k) r) l (RoofSet.arrange l.tiles)
    (RoofSet.arrange_inj l.tiles) l.tiles.length

theorem roofWidth_run (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    RoofWidth A r k M F n b (compileClock A r k C M F n b).1 (routeClock A r k).1.1 :=
  roofWidth r k data capacity _

end VertexDecision.Scan
