import VertexDecision.RecipePlan
import VertexDecision.AutoOrder
import VertexDecision.GridScore

namespace VertexDecision.Cap.Patch.Select
open Flare
abbrev Space := GridSweep.Point

structure Wall where
  a : Point
  span : Point
  speed : Point
  rate : ℚ

def wallAt (p q a : Point) (H z α : ℚ) : Wall :=
  let v := q-p
  let u := a-p
  let t := (v.1*u.2-v.2*u.1)/(dot v v*(H-z))
  ⟨p,v,(t*(-v.2),t*v.1),α⟩

def Wall.fit (u : Wall) (b i : Bool) (h r : ℚ) : Point × ℚ :=
  let y := u.rate*h
  let t := if b then 1-(if i then y else y+y^2) else (if i then y+y^2 else y)
  let v := -h*(1+r*t*(1-t))
  (u.a + t • u.span + v • u.speed,v)

structure Header (V T P : Type) where
  origin : V → Point
  wall : Bool → P → Wall
  key : Bool → P → Side T
  H : ℚ
  h : ℚ
  ν : ℚ
  δ : ℚ
  r : ℚ

variable {V T P I : Type} {k : ℕ}
namespace Header
variable (m : Header V T P) (q : Recipe V T P I k) (n : ℕ)

def mini (s : Side T) : Point :=
  let x := q.centers n s.2
  x + m.ν • (x-m.origin (q.base (s.1+2,s.2)))

def top := m.H + m.h*(1+m.r)

def mouth (b : Bool) (p : P) (i : Bool) := (m.wall b p).fit b i m.h m.r

def notch (b : Bool) (p : P) : Point :=
  let A := (m.mouth b p false).1
  let B := (m.mouth b p true).1
  (1-m.ν) • ((2:ℚ)⁻¹ • (A+B)) + m.ν • m.mini q n (m.key b p)

def slotXY (b : Bool) (p : P) : Fin 3 → Point
  | 0 => (m.mouth b p false).1
  | 1 => m.notch q n b p
  | 2 => (m.mouth b p true).1

def slotZ (b : Bool) (p : P) : Fin 3 → ℚ
  | 0 => m.H-(m.mouth b p false).2
  | 1 => m.top
  | 2 => m.H-(m.mouth b p true).2

def uv : Corner V T P → Point
  | .inl v => m.origin v
  | .inr (i,.inl (.inl t)) => m.mini q n (i,t)
  | .inr (i,.inl (.inr p)) => m.slotXY q n false p i
  | .inr (i,.inr p) => m.slotXY q n true p i

def level : Corner V T P → ℚ
  | .inl _ => m.H
  | .inr (_,.inl (.inl _)) => m.top
  | .inr (i,.inl (.inr p)) => m.slotZ false p i
  | .inr (i,.inr p) => m.slotZ true p i

def location (i : Corner V T P) : Space :=
  let y := m.uv q n i
  (y.1,m.δ*y.2,m.level i)

def switches (c : I) :=
  let t := q.tri c
  let u (i) := (m.uv q n i).1
  Pins.Parameters.flipLong (u (.inr t.a)) (u (.inr t.b)) (u t.c)

end Header

noncomputable section

theorem cast2_add (a b : Point) : cast2 (a+b) = cast2 a + cast2 b := by ext <;> simp [cast2]
theorem cast2_sub (a b : Point) : cast2 (a-b) = cast2 a - cast2 b := by ext <;> simp [cast2]
theorem cast2_smul (a : Point) (r : ℚ) : cast2 (r • a) = (r:ℝ) • cast2 a := by
  ext <;> simp [cast2]

structure Wall.Rel (w : Wall) (C : WallLine.Frame) (α : ℝ) : Prop where
  start : cast2 w.a = C.p
  dist : cast2 w.span = C.span
  move : cast2 w.speed = C.speed
  step : (w.rate:ℝ) = α

theorem wallAt_ok (p q a : Point) (H z α : ℚ) :
    (wallAt p q a H z α).Rel (WallLine.fitted (cast2 p) (cast2 q) (cast2 a) H z) α := by
  refine ⟨rfl,cast2_sub q p,?_,rfl⟩
  ext <;> simp [cast2,wallAt,WallLine.fitted,WallLine.Frame.speed,WallLine.Frame.span,
    Cell.turn,Plane.det,dot,sq2,dot2]

theorem Wall.Rel.coords {w : Wall} {C : WallLine.Frame} {α : ℝ}
    (e : w.Rel C α) (b i : Bool) (h r : ℚ) :
    cast2 (w.fit b i h r).1 = C.plan (WallLine.slotPoint b i α h r) ∧
      ((w.fit b i h r).2:ℝ) = (WallLine.slotPoint b i α h r).2 := by
  simp only [fit,cast2_add,cast2_smul,e.start,e.dist,e.move,WallLine.Frame.plan,
    WallLine.slotPoint,WallLine.bend,WallLine.bulge,WallLine.tick,apply_ite Rat.cast,
    Rat.cast_add,Rat.cast_mul,Rat.cast_one,Rat.cast_pow,Rat.cast_sub,Rat.cast_neg,e.step,and_true]

end
end VertexDecision.Cap.Patch.Select
