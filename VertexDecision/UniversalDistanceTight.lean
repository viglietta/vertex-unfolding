import VertexDecision.UniversalDistanceAssembly

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

open SocketBlock (Piece)
variable {h : 0 < u} {l t c d : V2} {S : Set V2}

theorem rigid_limit (rig : sq2 (x-y) = sq2 (c-d)) (step : dist c d ≤ r)
    (pos : 0 ≤ s) (size : 2*r^2 ≤ s^2) : dist x y ≤ s := by
  simp only [sq2,dot2,Prod.fst_sub,Prod.snd_sub] at rig
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at step ⊢
  have e := pow_le_pow_left₀ (abs_nonneg _) step.1 2
  have g := pow_le_pow_left₀ (abs_nonneg _) step.2 2
  rw [sq_abs] at e g
  constructor <;> apply le_of_sq_le_sq _ pos <;> rw [sq_abs] <;>
    nlinarith only [rig,size,e,g,sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]

theorem Box.by_pivot {z : ℝ} (m : Motion) (b : Box c r S)
    (sw : dist (m.go c) d ≤ s) (pos : 0 ≤ z) (size : 2*r^2 ≤ z^2) (total : z+s ≤ 74) :
    Box d 74 (m.go '' S) := by
  rintro _ ⟨x,hx,rfl⟩
  have w := rigid_limit (c:=x) (d:=c) (x:=m.go x) (y:=m.go c)
    (Lock.Plate.world_dist m.basis _ _) (b x hx) pos size
  exact (dist_triangle _ _ _).trans ((add_le_add w sw).trans total)

theorem rack_bound {long : Bool} {v : XY} {M : Piece → Motion}
    (f : Lattice.At u v (c-((0,50):V2))) (e : (SocketBlock.board (barMark h long) v).rigid M)
    (move : Attached u (SocketBlock.packageFor (barMark h long) v) M l t)
    (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) t) (b : Bool) (i : Bar.Node) :
    let k := Piece.rack b i
    Box c 74 ((scaledM (unit u) M k).go ''
      samples u ((SocketBlock.board (barMark h long) v).corners k)) := by
  rintro k _ ⟨x,hx,rfl⟩
  have w := rack_box h c f b i x hx
  have g : dist (x + if b then t else l) x ≤ 1/100 := drift (by cases b; exact lo; exact hi)
  unfold k
  rw [rack_move e move]
  exact (dist_triangle _ _ _).trans ((add_le_add g w).trans (by norm_num))

theorem bar_bound {long : Bool} {v : XY} {M : Piece → Motion}
    (hu : 10^9 ≤ u) (f : Lattice.At u v (c-((0,50):V2)))
    (e : (SocketBlock.board (barMark h long) v).rigid M)
    (move : Attached u (SocketBlock.packageFor (barMark h long) v) M l t)
    (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) t) (k : Piece) :
    Box c 74 ((scaledM (unit u) M k).go ''
      samples u ((SocketBlock.board (barMark h long) v).corners k)) := by
  have w := bar_center hu f e move lo hi k
  cases k with
  | rack b i => exact rack_bound f e move lo hi b i
  | stick =>
    exact Box.by_pivot (z:=73) _ (pin_box h long) w
      (by norm_num) (by norm_num) (by norm_num [swing])
  | cap =>
    exact Box.by_pivot (z:=2) _ (cap_box h) w
      (by norm_num) (by norm_num) (by norm_num [swing])

theorem smaller (hu : 10^9 ≤ u) (h : 0 < u) (z : Slot) (i : Fin 8) (k : Device)
    (index : k = .hinge → i = 3) (M : Pieces k → Motion)
    (e : (Lattice.station u h z i k).data.rigid M)
    (move : Attached u (Lattice.station u h z i k) M l t)
    (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) t) (j : Pieces k) :
    Box (focus z i) 74 ((scaledM (unit u) M j).go ''
      samples u ((Lattice.station u h z i k).data.corners j)) := by
  have w := device_center hu h z i k index M e move lo hi j
  cases k with
  | check t =>
    exact Box.by_pivot (z:=8) _ (panel_box hu z i t j) w
      (by norm_num) (by norm_num) (by norm_num)
  | hinge =>
    exact Box.by_pivot (z:=13) _ (tether_box hu z j) w
      (by norm_num) (by norm_num) (by norm_num)
  | bar long =>
    have k : Lattice.At u (Lattice.grid u (0,50)) (0,50) := by
      simpa [realPt] using Lattice.grid_ok u (0,50)
    exact bar_bound (h:=h) (long:=long) hu ((Lattice.focus_ok u z i).sub k) e move lo hi j

theorem Registered.tight {D : Design Q s} {M : Lattice.Parts Q → Motion}
    (hu : 10^9 ≤ u) (b : Bounded D (1/100)) (r : Registered D h M) (e : Local h M)
    (k : Lattice.Parts Q) : Box (site k.1) 74 (area h (scaledM (unit u) M) k) := by
  obtain ⟨a,k⟩ := k
  obtain ⟨l,t⟩ := endpoints (s:=a.val.port.slot) (L:=n+3*m) a.val.use
  exact smaller hu h _ _ _ (hinge_index a) _ (e a) (r a) (b _ l) (b _ t) k

end VertexDecision.Universal.Distance
