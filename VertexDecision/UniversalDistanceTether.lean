import VertexDecision.UniversalDistancePanel

noncomputable section
namespace VertexDecision.Universal.Distance
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open VertexDecision.Universal.Lattice (Address rate)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {s r : ℝ}
  {p q : Port} {x y : V2} {z w : Slot} {i j : Fin 8} {a b : Address Q}

open VertexDecision.Universal.Lattice (At read Member)

def tetherOrigin (z : Slot) (e : Member) :=
  match e with
  | .first | .last => (0:V2)
  | _ => focus z 3

theorem tether_box (hu : 10^9 ≤ u) (z : Slot) (e : Member) :
    Box (tetherOrigin z e) 9 (samples u (Member.keep u (Lattice.firstTip u z) e)) := by
  have pos := Lattice.positive hu
  have tiny := Lattice.tiny hu
  have r := abs_le.mp (show |rate u| ≤ 1 by rw [abs_of_pos tiny.1]; linarith only [tiny.2])
  have d := sq_nonneg (rate u)
  have y : rate u ^ 2 ≤ 1 := by nlinarith only [r]
  have top := Lattice.firstTip_ok pos z
  have low := Lattice.second_ok pos top
  have t := Lattice.half_ok u
  have a := Lattice.halfRate_ok pos
  have b := Lattice.reach_ok pos
  have c := Lattice.twentieth_ok u
  have sq := Lattice.square_ok pos
  have p := Lattice.hub_ok pos
  have zero := Lattice.LR.zero u
  have k := low.add ((Lattice.eight_ok u).neg.xy sq)
  have diag : At u (Member.diag u) (rate u^2,-rate u^2) := sq.xy sq.neg
  apply samples_box
  intro w hw
  cases e <;> simp only [Member.keep,List.mem_cons,List.not_mem_nil,or_false] at hw
  case' top | low => rcases hw with rfl|rfl|rfl|rfl
  case' first | last => rcases hw with rfl|rfl
  case' upperKey | lowerKey => rcases hw with rfl|rfl|rfl
  all_goals
    simp only [top.read_eq pos,
      (top.add (t.xy a)).read_eq pos,
      (top.add (t.neg.xy a)).read_eq pos,
      (top.add (zero.xy b)).read_eq pos,
      low.read_eq pos,
      (low.add (t.xy a.neg)).read_eq pos,
      (low.add (t.neg.xy a.neg)).read_eq pos,
      (low.sub (zero.xy b)).read_eq pos,
      (At.zero u).read_eq pos,
      diag.read_eq pos,
      (top.add (p.add (c.neg.xy c.neg))).read_eq pos,
      (top.add (p.add (c.xy c.neg))).read_eq pos,
      (top.add (p.add (zero.xy c))).read_eq pos,
      k.read_eq pos,
      (k.add (c.xy zero)).read_eq pos,
      (k.add (zero.xy c)).read_eq pos]
  all_goals
    rw [← near_iff]
    simp [Slide.Near,abs_le,tetherOrigin,Trace.firstTip,Slide.N,Universal.hub,Universal.second]
    repeat' apply And.intro
  all_goals linarith only [r,d,y]

end VertexDecision.Universal.Distance
