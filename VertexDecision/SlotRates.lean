import VertexDecision.SlotBatch

noncomputable section
namespace VertexDecision.Cap
open Flare Plane Cell Filter _root_.Topology

namespace WallLine
variable {C : Frame} {a b : V2} {u v α ε : ℝ}

def Frame.length (C : Frame) := Real.sqrt (sq2 C.span)
def Frame.Regular (C : Frame) (ε α : ℝ) := 2*ε < α*C.length ∧ α*C.length < 3*ε

theorem Frame.Good.length_pos (g : C.Good) : 0 < C.length := Real.sqrt_pos.mpr g.span_pos

theorem Frame.Regular.pos (p : 0 < ε) (g : C.Good) (k : C.Regular ε α) : 0 < α :=
  pos_of_mul_pos_left ((by positivity : 0 < 2*ε).trans k.1) g.length_pos.le

theorem Frame.Good.regular (g : C.Good) (p : 0 < ε) :
    ∃ α, ScalarQ α ∧ C.Regular ε α := by
  have m : 2*ε/C.length < 3*ε/C.length :=
    div_lt_div_of_pos_right (by linarith) g.length_pos
  obtain ⟨q,l,r⟩ := exists_rat_btwn m
  exact ⟨q,⟨q,rfl⟩,(div_lt_iff₀ g.length_pos).mp l,(lt_div_iff₀ g.length_pos).mp r⟩

theorem Frame.size (C : Frame) (v : V2) :
    sq2 (C.plan v-C.p) = sq2 C.span * v.1^2 + sq2 C.speed * v.2^2 ∧
    sq2 (C.plan v-C.q) = sq2 C.span * (1-v.1)^2 + sq2 C.speed * v.2^2 := by
  simp [plan,span,speed,sq2,dot2]
  constructor <;> ring

theorem Frame.Good.shift (g : C.Good) {t y : ℝ} (p : 0 < ε)
    (k : C.Regular ε α) (q : 1 ≤ y)
    (e : sq2 C.span*t^2 + sq2 C.speed*y^2 < ε^2) :
    2*|t| < α*y ∧ sq2 C.speed < ε^2 := by
  have eq : C.length^2 = sq2 C.span := Real.sq_sqrt g.span_pos.le
  have a : 0 ≤ sq2 C.speed := by
    unfold sq2 dot2
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have m : (|t| * C.length)^2 < ε^2 := by
    rw [mul_pow,sq_abs,eq,mul_comm]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg a (_root_.sq_nonneg _))) e
  have b : |t| * C.length < ε := by
    nlinarith only [p,m]
  have d : 2*|t| < α := (mul_lt_mul_iff_left₀ g.length_pos).mp
    (by rw [mul_assoc]; exact (mul_lt_mul_of_pos_left b (by norm_num : (0:ℝ) < 2)).trans k.1)
  refine ⟨d.trans_le (le_mul_of_one_le_right (k.pos p g).le q),?_⟩
  exact (le_mul_of_one_le_right a (one_le_pow₀ q)).trans_lt
    ((le_add_of_nonneg_left (mul_nonneg g.span_pos.le (_root_.sq_nonneg _))).trans_lt e)

theorem Mounted.bounds (m : Mounted C a b u v) (p : 0 < ε)
    (k : C.Regular ε α) (r : u+1 < C.H) (s : v+1 < C.H)
    (l : sq2 (C.p-a) < ε^2) (t : sq2 (C.q-b) < ε^2) :
    Inside (C.chart a u) α ∧ 2*|1-(C.chart b v).1| < α*(C.H-v) ∧ sq2 C.speed < ε^2 := by
  have e := (C.size (C.chart a u)).1
  have f := (C.size (C.chart b v)).2
  rw [m.fromA] at e
  rw [m.fromB] at f
  have symm (x y : V2) : sq2 (x-y) = sq2 (y-x) := by simp [sq2,dot2]; ring
  rw [symm,e] at l
  rw [symm,f] at t
  have a' := m.positive.shift p k (show 1 ≤ C.H-u by linarith) l
  have b' := m.positive.shift p k (show 1 ≤ C.H-v by linarith) t
  exact ⟨a'.1,b'.1,a'.2⟩

end WallLine
namespace Pins
open Plates WallLine Outline

variable {U K R : Type} (A : Pins U K R)
variable [Fintype R]

def walls (X : A.Bottom → V2) (pos : A.Bottom → V3) (Y : Belt R → V2)
    (H : ℝ) (w : Option A.WallIndex) := A.fence X pos Y H (A.plates.mark w)

def planFoot (X : A.Bottom → V2) (w : Option A.WallIndex) := X (A.foundation.floor w)
def planZ (pos : A.Bottom → V3) (w : Option A.WallIndex) := (pos (A.foundation.floor w)).2.2

theorem plan_start (w : Option A.WallIndex) : A.plan.base (A.plan.wall w) = A.plates.mark w :=
  congrFun (A.plates.layout_boundary A.visible) w

theorem plan_end (w : Option A.WallIndex) : A.plan.base (turn (A.plan.wall w)) =
    A.plates.march (A.plates.mark w) := by
  rw [A.plan.follow,A.plan_start,A.ordered,A.plates.marked]

variable {A} {X : A.Bottom → V2} {pos : A.Bottom → V3} {H l ε : ℝ} {P : Belt R → V2}
variable (h : A.Neat X (A.pick X pos H l P) ε) (s : A.SpanX X) (p : 0 < l) (q : 0 < ε)
variable (t : ∀ b, (pos b).2.2 + 1 < H)
include h s p t

theorem Neat.mounted (w : Option A.WallIndex) :
    Mounted (A.walls X pos (A.pick X pos H l P) H w) (A.planFoot X w)
      (A.planFoot X (A.plan.succ w)) (A.planZ pos w) (A.planZ pos (A.plan.succ w)) := by
  have same : A.foundation.floor (A.plan.succ w) =
      A.plates.ground (A.plates.march (A.plates.mark w)) :=
    congrArg A.plates.ground (A.plates.marked w)
  unfold planFoot planZ
  rw [same]
  exact h.mount s p (fun b => by linarith [t b]) _

include q
theorem Neat.rising (α : Option A.WallIndex → ℝ)
    (k : ∀ w, (A.walls X pos (A.pick X pos H l P) H w).Regular ε (α w)) :
    let Y := A.pick X pos H l P
    let C := A.walls X pos Y H
    A.plan.Rising Y C α (A.planFoot X) (A.planZ pos) ∧ ∀ w, sq2 (C w).speed < ε^2 := by
  intro Y C
  have bounds (w) : Inside ((C w).chart (A.planFoot X w) (A.planZ pos w)) (α w) ∧
      2*|1-((C w).chart (A.planFoot X (A.plan.succ w)) (A.planZ pos (A.plan.succ w))).1| <
        α w*((C w).H-A.planZ pos (A.plan.succ w)) ∧ sq2 (C w).speed < ε^2 := by
    apply (h.mounted s p t w).bounds q (k w) (t _) (t _) (h.near (A.plates.mark w))
    have same : A.foundation.floor (A.plan.succ w) =
        A.plates.ground (A.plates.march (A.plates.mark w)) :=
      congrArg A.plates.ground (A.plates.marked w)
    unfold planFoot
    rw [same]
    exact h.near _
  exact ⟨⟨fun w => by rw [A.plan_start]; rfl,fun w => by rw [A.plan_end]; rfl,
    h.mounted s p t,fun w => (bounds w).1,fun w => (bounds w).2.1⟩,fun w => (bounds w).2.2⟩

end Pins
end VertexDecision.Cap
