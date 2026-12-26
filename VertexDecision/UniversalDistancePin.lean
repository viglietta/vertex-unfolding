import VertexDecision.UniversalDistanceBind

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

open VertexDecision.Universal.Lattice (Member)
open VertexDecision.Universal.Lattice.Member
variable {h : 0 < u} {M : Member → Motion} {l t : V2}

theorem diag_move (hu : 10^9 ≤ u) (f : Motion) :
    dist (f.go (read u (diag u))) (f.go 0) ≤ 2 := by
  have w := Lattice.tiny hu
  have atD : Lattice.At u (diag u) (rate u^2,-rate u^2) :=
    (Lattice.square_ok (Lattice.positive hu)).xy (Lattice.square_ok (Lattice.positive hu)).neg
  rw [atD.read_eq (Lattice.positive hu),← near_iff]
  have k {x : V2} (e : sq2 x = sq2 (((rate u^2,-rate u^2):V2)-0)) : Slide.Near 2 x := by
    simp only [Slide.Near,abs_le]
    simp [sq2,dot2] at e
    have a : rate u^4 ≤ 1 := by linarith only [pow_le_pow_left₀ w.1.le w.2 4]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> nlinarith only [e,a,sq_nonneg x.1,sq_nonneg x.2]
  exact k (Lock.Plate.world_dist f.basis _ _)

theorem tether_center (hu : 10^9 ≤ u)
    (e : (block u (Lattice.firstTip u z)).data.rigid M)
    (move : Attached u (block u (Lattice.firstTip u z)) M l t)
    (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) t) (k : Member) :
    dist ((scaledM (unit u) M k).go (tetherOrigin z k)) (focus z 3) ≤ 55 := by
  have pos := Lattice.positive hu
  have link : (scaledM (unit u) M top).go (read u (Lattice.firstTip u z)) =
      (scaledM (unit u) M first).go (read u 0) :=
    scaled_pin pos e (i:=top) (j:=first) (v:=Lattice.firstTip u z) (w:=0) (.head _)
  rw [read_zero pos,move.1 _ (.head _),(Lattice.firstTip_ok pos z).read_eq pos] at link
  have r : dist ((scaledM (unit u) M first).go 0) (focus z 3) ≤ 2 := by
    rw [← link,← near_iff]
    have tiny := Lattice.tiny hu
    have d : rate u^2 ≤ 1 := by linarith only [pow_le_pow_left₀ tiny.1.le tiny.2 2]
    simp [Trace.firstTip,Slide.Near,abs_le,Slide.N] at lo ⊢
    repeat' apply And.intro
    all_goals linarith only [lo,d,sq_nonneg (rate u)]
  cases k with
  | top => rw [move.1 _ (.head _)]; exact (drift lo).trans (by norm_num)
  | low => rw [move.2 _ (.head _)]; exact (drift hi).trans (by norm_num)
  | upperKey => rw [move.1 _ (.tail _ (.head _))]; exact (drift lo).trans (by norm_num)
  | lowerKey => rw [move.2 _ (.tail _ (.head _))]; exact (drift hi).trans (by norm_num)
  | first => exact r.trans (by norm_num)
  | last =>
    have w : (scaledM (unit u) M first).go (read u (diag u)) =
        (scaledM (unit u) M last).go (read u 0) :=
      scaled_pin pos e (i:=first) (j:=last) (v:=diag u) (w:=0) (.tail _ (.head _))
    rw [read_zero pos] at w
    rw [tetherOrigin,← w]
    exact (dist_triangle _ _ _).trans ((add_le_add (diag_move hu _) r).trans (by norm_num))

end VertexDecision.Universal.Distance
