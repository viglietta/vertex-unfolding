import VertexDecision.LowWidths

noncomputable section
namespace VertexDecision.Cap.WallLine
open Flare Plane Cell Filter _root_.Topology Sections

structure Frame where
  p : V2
  q : V2
  H : ℝ
  rate : ℝ

namespace Frame
variable (C : Frame)

def span := C.q-C.p
def speed := C.rate • (-C.span.2,C.span.1)
def plan (v : V2) := C.p + v.1 • C.span + v.2 • C.speed
def position (d : ℝ) (v : V2) := Pins.realize d (C.H-v.2) (C.plan v)
def chart (a : V2) (z : ℝ) : V2 := (shadow C.p C.q a,C.H-z)
def angle := C.rate * sq2 C.span
def Good := 0 < C.angle

theorem signs (x y z : V2) : Cell.turn (C.plan x) (C.plan y) (C.plan z) =
    C.angle * Cell.turn x y z := by
  simp only [plan,speed,angle,Cell.turn,sq2,det,dot2,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem read (v : V2) : Cell.turn C.p C.q (C.plan v) = C.angle * v.2 := by
  simp [plan,angle,span,speed,Cell.turn,det,sq2,dot2]
  ring

theorem shadow_plan (v : V2) (ok : 0 < sq2 C.span) : shadow C.p C.q (C.plan v) = v.1 := by
  apply (div_eq_iff ok.ne').mpr
  simp [plan,speed,span,sq2,dot2]
  ring

theorem extension (a : V2) (z : ℝ) (ok : 0 < sq2 C.span)
    (e : Cell.turn C.p C.q a = C.angle * (C.H-z)) :
    C.plan (C.chart a z) = a := by
  let S := C.span
  have dot : dot2 S (a-C.p) = shadow C.p C.q a * sq2 S :=
    (div_mul_cancel₀ _ ok.ne').symm
  have det' : det S (a-C.p) = C.rate * sq2 S * (C.H-z) := e
  apply Prod.ext
  · have h : sq2 S * ((C.plan (C.chart a z)).1 - a.1) = 0 := by
      change sq2 S * ((C.p.1 + shadow C.p C.q a * S.1 + (C.H-z)*(C.rate * -S.2)) - a.1) = _
      simp only [sq2,dot2,det] at dot det' ⊢
      simp only [Prod.fst_sub,Prod.snd_sub] at dot det'
      linear_combination -S.1 * dot + S.2 * det'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ok.ne')
  · have h : sq2 S * ((C.plan (C.chart a z)).2 - a.2) = 0 := by
      change sq2 S * ((C.p.2 + shadow C.p C.q a * S.2 + (C.H-z)*(C.rate * S.1)) - a.2) = _
      simp only [sq2,dot2,det] at dot det' ⊢
      simp only [Prod.fst_sub,Prod.snd_sub] at dot det'
      linear_combination -S.2 * dot - S.1 * det'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ok.ne')

def level (d : ℝ) : Form :=
  ⟨-d*C.span.2,C.span.1,d*C.angle,d*(C.span.2*C.p.1-C.span.1*C.p.2-C.angle*C.H)⟩

theorem zero_level (d : ℝ) (v : V2) : (C.level d).atPt (C.position d v) = 0 := by
  have k := C.read v
  change C.span.1*((C.plan v).2-C.p.2)-C.span.2*((C.plan v).1-C.p.1) = C.angle*v.2 at k
  simp only [level,Form.atPt,position,Pins.realize]
  linear_combination d*k

theorem level_move (d : ℝ) (x : V2) (z : ℝ) :
    (C.level d).atPt (Pins.realize d z x) =
      d * (Cell.turn C.p C.q x + C.angle * (z-C.H)) := by
  simp [level,Form.atPt,span,Pins.realize,Cell.turn,det]
  ring

def test (d : ℝ) (x y : V2) : Form :=
  ⟨-d*((C.plan y).2-(C.plan x).2),(C.plan y).1-(C.plan x).1,0,
    d*((C.plan y).2*(C.plan x).1-(C.plan y).1*(C.plan x).2)⟩

theorem evaluation (d : ℝ) (x y z : V2) :
    (C.test d x y).atPt (C.position d z) = d*C.angle*Cell.turn x y z := by
  rw [mul_assoc,← C.signs]
  simp only [test,Form.atPt,position,Pins.realize,Cell.turn,det,Prod.fst_sub,Prod.snd_sub]
  ring

theorem home : C.plan (0,0) = C.p := by simp [plan]
theorem away : C.plan (1,0) = C.q := by simp [plan,span]

variable {C}

theorem Good.span_pos (g : C.Good) : 0 < sq2 C.span := by
  apply Compass.pos
  intro e
  unfold Good angle at g
  simp [e,sq2,dot2] at g

theorem Good.rate_pos (g : C.Good) : 0 < C.rate :=
  pos_of_mul_pos_left g g.span_pos.le

theorem Good.simple (g : C.Good) : Function.Injective C.plan := by
  intro x y e
  apply Prod.ext
  · rw [← C.shadow_plan x g.span_pos,← C.shadow_plan y g.span_pos,e]
  · exact mul_left_cancel₀ (show C.angle ≠ 0 from g.ne') (by rw [← C.read,← C.read,e])

theorem Good.flat (g : C.Good) {d : ℝ} (hd : 0 < d) {F : Set V3}
    (incl : F ⊆ Set.range (C.position d)) :
    Separation.FlatFace F := by
  refine ⟨C.level d,fun x h => ?_,Pins.realize d (C.H+1) C.p,?_⟩
  · obtain ⟨v,rfl⟩ := incl h
    exact C.zero_level d v
  · rw [C.level_move,Slice.start]
    simpa using (mul_pos hd (show 0 < C.angle from g)).ne'

theorem Good.strict (g : C.Good) {d : ℝ} (hd : 0 < d) (x y : V2) :
    (C.test d x y).atPt (C.position d x) = 0 ∧
    (C.test d x y).atPt (C.position d y) = 0 ∧
    ∀ z, 0 < Cell.turn x y z → 0 < (C.test d x y).atPt (C.position d z) := by
  simp only [C.evaluation,Slice.start,Slice.finish,mul_zero]
  exact ⟨trivial,trivial,fun _ p => mul_pos (mul_pos hd g) p⟩

end Frame
end VertexDecision.Cap.WallLine
