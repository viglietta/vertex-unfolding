import VertexDecision.SlotCurve
import VertexDecision.Slotted

noncomputable section
namespace VertexDecision.Cap.WallLine
open Flare Plane Cell Filter _root_.Topology

variable {C : Frame} {p a b : V2} {α h r u v : ℝ}

theorem Frame.Good.hub (g : C.Good) (k : Faces C.p C.q p) :
    ∃ x : V2, C.plan x = p ∧ 0 < x.1 ∧ x.1 < 1 ∧ 0 < x.2 := by
  let z := C.H - Cell.turn C.p C.q p / C.angle
  have t : C.H-z = Cell.turn C.p C.q p / C.angle := sub_sub_cancel _ _
  have m := k.1
  rw [Cell.rotate] at m
  refine ⟨C.chart p z,C.extension p z g.span_pos (by rw [t,mul_div_cancel₀ _ g.ne']),
    div_pos k.2.1 g.span_pos,(div_lt_one g.span_pos).mpr ?_,?_⟩
  · have e : sq2 C.span - dot2 C.span (p-C.p) = dot2 (C.p-C.q) (p-C.q) := by
      simp [Frame.span,sq2,dot2]; ring
    exact sub_pos.mp (e.symm ▸ k.2.2)
  · change 0 < C.H-z
    rw [t]
    exact div_pos m g

theorem Frame.Good.enter (g : C.Good) (k : Faces C.p C.q p)
    (s : Small α h r) (e i : Bool) :
    0 < Cell.turn C.p (C.plan (slotPoint e i α h r)) p := by
  obtain ⟨x,rfl,l,_,q⟩ := g.hub k
  have f := s.inner e i
  rw [← C.home,C.signs]
  exact mul_pos g (enter_hub s.rise s.weak f.1 f.2 l.le q)

theorem Frame.Good.leave (g : C.Good) (k : Faces C.p C.q p)
    (s : Small α h r) (e i : Bool) :
    0 < Cell.turn (C.plan (slotPoint e i α h r)) C.q p := by
  obtain ⟨x,rfl,_,l,q⟩ := g.hub k
  have f := s.inner e i
  rw [← C.away,C.signs]
  exact mul_pos g (leave_hub s.rise s.weak f.1 f.2 l.le q)

theorem Frame.Good.middle (g : C.Good) (k : Faces C.p C.q p)
    (s : Small α h r) {e i f j : Bool} (before : tick e i α h < tick f j α h) :
    0 < Cell.turn (C.plan (slotPoint e i α h r)) (C.plan (slotPoint f j α h r)) p := by
  obtain ⟨x,rfl,l,m,q⟩ := g.hub k
  rw [C.signs]
  exact mul_pos g (between_low s.rise s.weak (s.inner e i).1 before (s.inner f j).2 l.le m.le q.le)

theorem Frame.Good.outside (g : C.Good) (s : Small α h r) (e i : Bool) :
    Cell.turn C.p C.q (C.plan (slotPoint e i α h r)) < 0 := by
  rw [C.read]
  exact mul_neg_of_pos_of_neg g (above s.rise s.weak (s.inner e i).1 (s.inner e i).2)

theorem Frame.slot_limit (C : Frame) (e i : Bool) (α r : ℝ) :
    Tendsto (fun h => C.plan (slotPoint e i α h r)) (𝓝 0) (𝓝 (if e then C.q else C.p)) := by
  have c : Continuous (fun h => C.plan (slotPoint e i α h r)) := by
    have k := smooth e i α r
    unfold plan
    fun_prop
  have eq : C.plan (slotPoint e i α 0 r) = if e then C.q else C.p := by
    cases e <;> rw [initial] <;> first | exact C.home | exact C.away
  rw [← eq]
  exact c.continuousAt.tendsto

def Inside (a : V2) (α : ℝ) := 2*|a.1| < α*a.2

theorem inward {s z : ℝ} (ok : Small α h r) {e i : Bool}
    (u : 0 < z) (k : 2*|s| < α*z)
    (t : ℝ) (m : α*h ≤ t) :
    0 < t*z + h*bulge r (tick e i α h)*s := by
  have lo := mul_le_mul_of_nonneg_right m u.le
  have hi := mul_lt_mul_of_pos_left k ok.rise
  have g := bulge_size ok.weak ok.mild (ok.inner e i).1 (ok.inner e i).2
  have a := mul_le_mul_of_nonneg_right (neg_le_abs s)
    (mul_nonneg ok.rise.le (by linarith only [g.1] : 0 ≤ bulge r (tick e i α h)))
  have b := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left g.2 ok.rise.le) (abs_nonneg s)
  linarith only [lo,hi,a,b]

theorem Mounted.starts (m : Mounted C a b u v) (k : Inside (C.chart a u) α)
    (s : Small α h r) (e i : Bool) :
    0 < Cell.turn a C.p C.q ∧ 0 < Cell.turn a C.p (C.plan (slotPoint e i α h r)) := by
  have signed (y : V2) : Cell.turn a C.p (C.plan y) =
      C.angle * (y.1*(C.H-u)-y.2*(C.chart a u).1) := by
    conv_lhs => rw [← m.fromA,← C.home,C.signs]
    congr 1
    simp [Cell.turn,det,Frame.chart]
    ring
  refine ⟨?_,?_⟩
  · rw [← C.away,signed]
    simpa using mul_pos (show 0 < C.angle from m.positive) (sub_pos.mpr m.belowA)
  · rw [signed]
    apply mul_pos (show 0 < C.angle from m.positive)
    simpa [slotPoint,bend] using inward (e := e) (i := i) s (sub_pos.mpr m.belowA) k
      (tick e i α h) (s.shifts e i).1

theorem Mounted.ends (m : Mounted C a b u v)
    (k : 2*|1-(C.chart b v).1| < α*(C.H-v)) (s : Small α h r) (e i : Bool) :
    Cell.turn b C.q C.p < 0 ∧ Cell.turn b C.q (C.plan (slotPoint e i α h r)) < 0 := by
  have signed (y : V2) : -Cell.turn b C.q (C.plan y) =
      C.angle * ((1-y.1)*(C.H-v)-y.2*(1-(C.chart b v).1)) := by
    conv_lhs => rw [← m.fromB,← C.away,C.signs]
    simp [Cell.turn,det,Frame.chart]
    ring
  rw [← neg_pos,← neg_pos (a := Cell.turn b C.q (C.plan _)),← C.home,signed,signed]
  constructor
  · simpa using mul_pos (show 0 < C.angle from m.positive) (sub_pos.mpr m.belowB)
  · apply mul_pos (show 0 < C.angle from m.positive)
    simpa [slotPoint,bend] using inward (e := e) (i := i) s (sub_pos.mpr m.belowB) k
      (1-tick e i α h) (by linarith only [(s.shifts e i).2])

end VertexDecision.Cap.WallLine
