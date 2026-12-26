import VertexDecision.PlateauCast
import VertexDecision.SweepDeck

namespace VertexDecision.Cap.Patch.Select
open GridSweep

def average (a b : Space) (r : ℚ) := (1-r) • a + r • b

theorem avg_cast (a b : Space) (r : ℚ) :
    xyz (average a b r) = mix (xyz a) (xyz b) r := by
  ext <;> simp [average,mix,xyz]

structure PatchUnit where
  base : GridSweep.Triangle
  script : Script
  z : ℚ
  mixed : Bool
  r : ℚ

namespace PatchUnit
variable (g : PatchUnit)

def apex : Space :=
  let p := average (average g.base.a g.base.b g.script.side.q) g.base.c g.script.toward.q
  (p.1,p.2.1,g.z)

def left := average g.apex g.base.a g.script.u.q
def right := average g.apex g.base.b g.script.v.q
def lower := average g.apex g.base.c (if g.mixed then g.r else g.script.w.q)

def raw : Knot → Space
  | .inl 0 => g.base.a
  | .inl 1 => g.base.b
  | .inl 2 => g.base.c
  | .inr 0 => average g.lower g.left g.script.x.q
  | .inr 1 => g.left
  | .inr 2 => average g.lower g.base.c (if g.mixed then g.r else g.script.z.q)
  | .inr 3 => g.right
  | .inr 4 => average g.lower g.right g.script.y.q

def clip (depth : ℚ) (m : Row) (i : Fin 3) :=
  let f := if g.mixed ∧ m = 2 ∧ i = 0 then g.r else 1
  average (g.raw (.inr m)) (g.raw (ray m i)) (f*depth)

noncomputable def plan : Blueprint :=
  g.script.read.build (xyz g.base.a) (xyz g.base.b) (xyz g.base.c) g.z g.mixed

theorem apex_ok : xyz g.apex = g.plan.D := by
  have a := avg_cast (average g.base.a g.base.b g.script.side.q) g.base.c g.script.toward.q
  rw [avg_cast g.base.a g.base.b g.script.side.q,Cut.cast,Cut.cast] at a
  have x := congrArg Prod.fst a
  have y := congrArg (fun x => x.2.1) a
  exact Prod.ext x (Prod.ext y rfl)

theorem left_ok : xyz g.left = g.plan.U := by rw [left,avg_cast,Cut.cast,apex_ok];rfl
theorem right_ok : xyz g.right = g.plan.V := by rw [right,avg_cast,Cut.cast,apex_ok];rfl
theorem lower_ok : xyz g.lower = g.plan.W g.r := by
  rw [lower,avg_cast,apply_ite Rat.cast,Cut.cast,apex_ok]
  rfl

theorem raw_ok (i : Knot) : xyz (g.raw i) = g.plan.raw g.r i := by
  rcases i with j|m
  · rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) j with rfl|rfl|rfl <;> rfl
  rcases (by decide : ∀ i : Row, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) m with
    rfl|rfl|rfl|rfl|rfl
  · rw [raw,avg_cast,lower_ok,left_ok,Cut.cast];rfl
  · exact g.left_ok
  · rw [raw,avg_cast,lower_ok,apply_ite Rat.cast,Cut.cast];rfl
  · exact g.right_ok
  rw [raw,avg_cast,lower_ok,right_ok,Cut.cast];rfl

theorem clip_ok (depth : ℚ) (m : Row) (i : Fin 3) :
    xyz (g.clip depth m i) = g.plan.rim g.script.read.rates depth g.r m i := by
  simp only [clip,avg_cast,raw_ok,Rat.cast_mul,apply_ite Rat.cast,Rat.cast_one]
  rfl

end PatchUnit
end VertexDecision.Cap.Patch.Select
