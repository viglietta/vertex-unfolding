import VertexDecision.RoofPaint
import VertexDecision.RoofScan

namespace VertexDecision.Scan
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 400000
open Cap Cap.Pins Cap.Patch Cap.Patch.Select

variable {U K R : Type} [Fintype U] [Fintype K] [Fintype R]
    [DecidableEq U] [DecidableEq K] [DecidableEq R]
    (A : Pins U K R) (r : R ≃ Fin (Fintype.card R)) (k : K ≃ Fin (Fintype.card K))

def leader := ((outline A (order k) (order_all k) r).wall none).2

def seams :=
  let l := roofSet A (order k) (order_all k) r
  dualTable (outline A (order k) (order_all k) r).mate l.tiles.data

def marks : Nonroot (leader A r k) → Fin 3 :=
  tag (leader A r k) 0 (seams A r k) (tiles A (order k) (order_all k) r).length

def routes : Links A.Tile (Nonroot (leader A r k)) :=
  tree (leader A r k) 0 (seams A r k) (tiles A (order k) (order_all k) r).length

open scoped Classical

omit [DecidableEq K] in
theorem routes_ok : (routes A r k).Tree ∧ A.plan.Hits (routes A r k) (marks A r k) := by
  have p := fits A (order k) (order_all k) r
  have e : leader A r k = A.plan.root := congrArg Prod.snd (p.wall none)
  have m : seams A r k = dualTable A.plan.mate (tiles A (order k) (order_all k) r) :=
    congrArg (fun f => dualTable f (tiles A (order k) (order_all k) r)) (funext p.mate)
  unfold routes marks
  rw [e,m]
  apply roofTree A.plan _ (tiles_all A (order k) (order_all k) r)
  simpa only [← Nat.card_eq_fintype_card] using A.tile_count

variable {A} {task : Prop} {n b : ℕ} {C M : R → Tilt.P2} {F : U → Tilt.P2}
    {w : U → ℝ} {j : A.Tile} {sel : Nonroot j → Fin 3} {G : Links A.Tile (Nonroot j)}

theorem roof_ok (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b)
    (hit : A.plan.Hits G sel) (tree : G.Tree) :
    let out := roof A r k C M F n b sel
    let head := (compile A r k C M F n b).head
    A.ReadyRun task (inputBits n (fixedBits n b) b) sel G out.order
      (GridSweep.xyz ∘ out.pos) head.M head.t := by
  let J := 1500*(baseBits n b+Fintype.card R+Fintype.card U+1)
  let a := (compile A r k C M F n b).head
  let N := precision (fixedBits n b) b
  let d := Sampling.rational N 3
  let l := roofSet A (order k) (order_all k) r
  have z := compile_ok data capacity r k sel
  dsimp only at z
  have y := compile_eq A M F r k C n b
  dsimp only at y
  rw [y] at z
  have t := gridAt_ok A (order k) M F (order_all k) (numbering r) d
  have val : (d:ℝ) = Sampling.tick N 3 := Sampling.real _ _
  rw [val] at t
  let base := fun v : A.Bottom => Tilt.compress d (projection A (order k) M F d v.val)
  have eq (v) : GridSweep.xyz (base v) = A.solid M F (Sampling.tick N 3) v := by
    rw [← val]
    exact (projected_bottom A (order k) M F (order_all k) d v).2.symm
  exact paint_ok data capacity hit tree
    (grid_ok A (order k) M F (order_all k) (numbering r)) t J a z.1 z.2
    (fits A (order k) (order_all k) r) base eq l (RoofSet.arrange l.tiles)
    (RoofSet.arrange_inj l.tiles) l.tiles.length

theorem layout_ok (data : A.PricedData task n C M F w)
    (capacity : Fintype.card U + 3 ≤ 4*b ∧ Fintype.card R + 27 ≤ 45*b) :
    let sel := marks A r k
    let out := roof A r k C M F n b sel
    let head := (compile A r k C M F n b).head
    A.ReadyRun task (inputBits n (fixedBits n b) b) sel (routes A r k) out.order
      (GridSweep.xyz ∘ out.pos) head.M head.t :=
  roof_ok r k data capacity (routes_ok A r k).2 (routes_ok A r k).1

end VertexDecision.Scan
