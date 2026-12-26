import VertexDecision.UniversalMouthCuts

noncomputable section
namespace VertexDecision.Universal.Mouth
open Flare Trace Trace.Build
open VertexDecision.Array (Equation)
open Distance (samples Box lead sheetArea Routed SameRegion near_iff Attached)
open VertexDecision.Universal.Lattice (At Member unit rate read)

variable {n m : ℕ} {Q : Fin m → Equation (Fin n)} {u : ℤ} {h : 0 < u}
    {z : Slot} {s : ℝ} {D : Design Q s} {M : Wire.Sheet u h Q → Motion}

def window (a b : V2) (e : Member) (x : V2) :=
  if e = .top ∨ e = .low then
    b.2-23/8 ≤ x.2 ∧ x.2 ≤ a.2+23/8 ∧ b.1-6 ≤ x.1 ∧ x.1 ≤ a.1+6
  else b.2-7/8 ≤ x.2 ∧ x.2 ≤ a.2+7/8

def pad (l r : V2) : Member → V2
  | .top | .upperKey => l
  | _ => r

theorem fixed (hu : 10^9 ≤ u) (z : Slot) {l r : V2}
    (lo : Slide.Near (1/100) l) (hi : Slide.Near (1/100) r)
    (e : Member) (f : e ≠ .first) (g : e ≠ .last)
    (w : XY) (hw : w ∈ Member.keep u (Lattice.firstTip u z) e) :
    window (focus z 3+l) (focus z 3+r) e (read u w + pad l r e) := by
  have pos := Lattice.positive hu
  have tiny := Lattice.tiny hu
  have bound := abs_le.mp (show |rate u| ≤ 1 by rw [abs_of_pos tiny.1]; linarith only [tiny.2])
  have d := sq_nonneg (rate u)
  have y : rate u ^ 2 ≤ 1 := by nlinarith only [bound]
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
  cases e <;> try contradiction
  all_goals simp only [Member.keep,List.mem_cons,List.not_mem_nil,or_false] at hw
  case' top | low => rcases hw with rfl|rfl|rfl|rfl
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
      (top.add (p.add (c.neg.xy c.neg))).read_eq pos,
      (top.add (p.add (c.xy c.neg))).read_eq pos,
      (top.add (p.add (zero.xy c))).read_eq pos,
      k.read_eq pos,
      (k.add (c.xy zero)).read_eq pos,
      (k.add (zero.xy c)).read_eq pos]
  all_goals
    simp [window,pad,Trace.firstTip,Slide.N,Universal.hub,Universal.second,Slide.Near,abs_le]
      at lo hi ⊢
    repeat' apply And.intro
  all_goals linarith only [lo,hi,bound,d,y]

end VertexDecision.Universal.Mouth
