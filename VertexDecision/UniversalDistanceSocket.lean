import VertexDecision.UniversalDistanceBind

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (Pieces StationPart layoutData blockAt read unit)

open SocketBlock (Piece own)
open SocketBlock.Piece
variable {h : 0 < u} {M : Piece → Motion} {l t c : V2} {v : XY} {long : Bool}

theorem bar_key (hu : 10^9 ≤ u) (long : Bool) :
    |Bar.shift (u^4) (if long then 10000000 else 0)| ≤ 1/1000 := by
  have w := Lattice.tiny hu
  rw [Lattice.rise_shift]
  split
  · rw [abs_of_nonneg (by positivity)]
    linarith only [pow_le_pow_left₀ w.1.le w.2 4]
  norm_num

theorem tip_bound (hu : 10^9 ≤ u) (f : Lattice.At u v (c-((0,50):V2)))
    (e : (SocketBlock.board (barMark h long) v).rigid M)
    (move : Attached u (SocketBlock.packageFor (barMark h long) v) M l t)
    (lo : Slide.Near (1/100) l) :
    dist ((scaledM (unit u) M stick).go (read u (barMark h long).tip)) (c+((0,50):V2)) ≤ 1/50 := by
  let w := own (barMark h long) v
  have pos : 0 < Bar.scale (u^4) := SocketBlock.scale_pos (by positivity)
  let Y := w.low pos
  let q := (barMark h long).tip
  have eq : (scaledM (unit u) M (rack false .stem)).go (read u v + Y.view M stick q)
      = (scaledM (unit u) M stick).go (read u (barMark h long).tip) :=
    view_coord Y rfl M stick q
  have k : |(Y.view M stick q).1| < 1/10000 ∧ |(Y.view M stick q).2 - 100| < 1/10000 :=
    (w.fixed pos).direction e (bar_key hu long)
  rw [← eq,move.1 _ (.head _),f.read_eq h,← near_iff]
  simp only [Slide.Near,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    abs_le,abs_lt] at lo k ⊢
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem rack_move (e : (SocketBlock.board (barMark h long) v).rigid M)
    (move : Attached u (SocketBlock.packageFor (barMark h long) v) M l t)
    (b : Bool) (i : Bar.Node) (x : V2) :
    (scaledM (unit u) M (rack b i)).go x = x + if b then t else l := by
  have a : M (rack b i) = M (rack b .stem) :=
    e.joined ((own (barMark h long) v).joined b i)
  have k : scaledM (unit u) M (rack b i) = scaledM (unit u) M (rack b .stem) :=
    congrArg (reduce (unit u)) a
  rw [k]
  cases b
  · exact move.1 _ (.head _) x
  exact move.2 _ (.head _) x

def swing : Piece → ℝ
  | .cap => 55
  | _ => 1/50

theorem bar_center (hu : 10^9 ≤ u) (f : Lattice.At u v (c-((0,50):V2)))
    (e : (SocketBlock.board (barMark h long) v).rigid M)
    (move : Attached u (SocketBlock.packageFor (barMark h long) v) M l t)
    (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) t) (k : Piece) :
    dist ((scaledM (unit u) M k).go (barOrigin h long c k)) c ≤ swing k := by
  have d := tip_bound hu f e move lo
  cases k with
  | rack b i =>
    simp only [swing]
    rw [barOrigin,rack_move e move]
    exact (drift (by cases b; exact lo; exact hi)).trans (by norm_num)
  | stick =>
    change dist _ _ ≤ 1/50
    apply midpoint_bound _ d
    have w : (scaledM (unit u) M (rack false (.arm true 17))).go (read u v) =
        (scaledM (unit u) M stick).go (read u 0) :=
      scaled_pin h e (i:=rack false (.arm true 17)) (j:=stick) (v:=v) (w:=0) (.head _)
    rw [read_zero h,rack_move e move,f.read_eq h] at w
    rw [← w]
    exact (drift lo).trans (by norm_num)
  | cap =>
    have w : (scaledM (unit u) M stick).go (read u (barMark h long).tip) =
        (scaledM (unit u) M cap).go (read u 0) :=
      scaled_pin h e (i:=stick) (j:=cap) (v:=(barMark h long).tip) (w:=0) (.tail _ (.head _))
    rw [read_zero h] at w
    rw [barOrigin,← w]
    have p : dist (c+((0,50):V2)) c ≤ 50 := by norm_num [← near_iff,Slide.Near]
    exact (dist_triangle _ _ _).trans ((add_le_add d p).trans (by norm_num : (1:ℝ)/50+50 ≤ 55))

end VertexDecision.Universal.Distance
