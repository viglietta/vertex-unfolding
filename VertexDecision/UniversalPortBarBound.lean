import VertexDecision.UniversalPortBarControls

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate read unit StationPart blockAt)
open SocketBlock (Piece)
open SocketBlock.Piece

set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option Elab.async false

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
  {x c l t : V2} {long : Bool} {v : XY} {M : Piece → Motion}

theorem inside_bar (h : dist x c ≤ 57) (lo : Slide.Near (1/100) l)
    (hi : Slide.Near (1/100) t) :
    (c+l).2-487/8 ≤ x.2 ∧ x.2 ≤ (c+t).2+487/8 := by
  rw [← near_iff] at h
  simp only [Slide.Near,Prod.snd_sub,Prod.snd_add,abs_le] at lo hi h ⊢
  constructor <;> linarith only [lo,hi,h]

theorem bar_height (hu : 10^9 ≤ u) (f : Lattice.At u v (c-((0,50):V2)))
    (e : (SocketBlock.board (barMark h long) v).rigid M)
    (move : Attached u (SocketBlock.packageFor (barMark h long) v) M l t)
    (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) t) (k : Piece)
    (hx : x ∈ (scaledM (unit u) M k).go ''
      samples u ((SocketBlock.board (barMark h long) v).corners k)) :
    (c+l).2-487/8 ≤ x.2 ∧ x.2 ≤ (c+t).2+487/8 := by
  have w := bar_center hu f e move lo hi k
  cases k with
  | rack b i => exact rack_height f e move lo hi b i hx
  | stick =>
    obtain ⟨a,ha,rfl⟩ := hx
    have d := pin_swing h long (scaledM (unit u) M stick) ha
    exact inside_bar ((dist_triangle _ _ _).trans ((add_le_add d w).trans
      (by norm_num [swing]))) lo hi
  | cap =>
    obtain ⟨a,ha,rfl⟩ := hx
    let m := scaledM (unit u) M cap
    have rig : sq2 (m.go a-m.go 0) = sq2 (a-0) := Lock.Plate.world_dist m.basis _ _
    have d : dist (m.go a) (m.go 0) ≤ 2 :=
      rigid_limit rig (cap_box h a ha) (by norm_num) (by norm_num)
    exact inside_bar ((dist_triangle _ _ _).trans ((add_le_add d w).trans
      (by norm_num [swing]))) lo hi

theorem bar_stock (hu : 10^9 ≤ u) (h : 0 < u) (z : Slot) (i : Fin 8) (d : Device)
    (hd : d = .bar long) (M : Lattice.Pieces d → Motion)
    (e : (Lattice.station u h z i d).data.rigid M)
    (move : Attached u (Lattice.station u h z i d) M l t)
    (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) t) (k : Lattice.Pieces d) :
    ∀ x ∈ (scaledM (unit u) M k).go '' samples u (Wire.stock u h z i d k),
      (focus z i+l).2-487/8 ≤ x.2 ∧ x.2 ≤ (focus z i+t).2+487/8 := by
  subst d
  intro x hx
  rw [Wire.stock,Wire.extra,List.append_nil] at hx
  have fifty : Lattice.At u (Lattice.grid u (0,50)) (0,50) := by
    simpa [realPt] using Lattice.grid_ok u (0,50)
  exact bar_height (h:=h) (long:=long) hu ((Lattice.focus_ok u z i).sub fifty) e move lo hi k hx

theorem bar_clearance (hu : 10^9 ≤ u) (D : Design Q (Lattice.rate u)) (h : 0 < u)
    (a : Address Q) (d : a.val.dev = .bar long) (M : StationPart a → Motion)
    (e : (blockAt u h a).data.rigid M)
    (attached : Attached u (blockAt u h a) M (D.pos a.val.port.slot.left)
      (D.pos a.val.port.slot.right)) (small : Bounded D (1/100))
    (k : StationPart a) :
    ∀ x ∈ (scaledM (unit u) M k).go '' samples u
        (Wire.stock u h a.val.port.slot a.val.port.num a.val.dev k),
      (site a+D.pos a.val.port.slot.left).2-487/8 ≤ x.2 ∧
      x.2 ≤ (site a+D.pos a.val.port.slot.right).2+487/8 := by
  have b := endpoints (s:=a.val.port.slot) (L:=n+3*m) a.val.use
  exact bar_stock hu h _ _ _ d M e attached (small _ b.1) (small _ b.2) k

end VertexDecision.Universal.Distance
