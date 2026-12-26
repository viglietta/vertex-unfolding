import Flare.Packing

noncomputable section
namespace VertexDecision.DiskSection
open Flare

abbrev Index := Fin 28

def next (i : Index) : Index := i+1

structure Axis where
  x : ℤ
  y : ℤ
  tilt : ℤ

structure Node where
  origin : Fin 3
  x : ℤ
  y : ℤ
  rise : ℤ
  axis : Axis

def node : Index → Node
  | 0 => ⟨0,-3000,0,0,⟨300,-4000,0⟩⟩
  | 1 => ⟨0,1000,300,0,⟨-282,2500,0⟩⟩
  | 2 => ⟨0,-1500,18,0,⟨-3,-2500,0⟩⟩
  | 3 => ⟨0,1000,15,0,⟨-3,2500,0⟩⟩
  | 4 => ⟨0,-1500,12,0,⟨-3,-2500,0⟩⟩
  | 5 => ⟨0,1000,9,0,⟨-3,2500,0⟩⟩
  | 6 => ⟨0,-1500,6,0,⟨-3,-2500,0⟩⟩
  | 7 => ⟨0,1000,3,0,⟨-3,2500,0⟩⟩
  | 8 => ⟨0,-1500,0,0,⟨0,-4500,0⟩⟩
  | 9 => ⟨2,3000,0,0,⟨-3,4000,0⟩⟩
  | 10 => ⟨2,-1000,-3,0,⟨-3,-4000,0⟩⟩
  | 11 => ⟨2,3000,-6,0,⟨-3,4000,0⟩⟩
  | 12 => ⟨2,-1000,-9,0,⟨-3,-4000,0⟩⟩
  | 13 => ⟨2,3000,-12,0,⟨-3,4000,0⟩⟩
  | 14 => ⟨2,-1000,-15,0,⟨-3,-4000,0⟩⟩
  | 15 => ⟨2,3000,-18,0,⟨-282,4000,0⟩⟩
  | 16 => ⟨2,-1000,-300,0,⟨300,-13000,0⟩⟩
  | 17 => ⟨2,12000,0,0,⟨1,1,1⟩⟩
  | 18 => ⟨1,-9000,21000,21000,⟨-10200,-10000,-21000⟩⟩
  | 19 => ⟨1,1000,10800,0,⟨-600,2000,0⟩⟩
  | 20 => ⟨1,-1000,10200,0,⟨-600,-2000,0⟩⟩
  | 21 => ⟨1,1000,9600,0,⟨-600,2000,0⟩⟩
  | 22 => ⟨1,-1000,9000,0,⟨-600,-2000,0⟩⟩
  | 23 => ⟨1,1000,8400,0,⟨-600,2000,0⟩⟩
  | 24 => ⟨1,-1000,7800,0,⟨-600,-2000,0⟩⟩
  | 25 => ⟨1,1000,7200,0,⟨-600,2000,0⟩⟩
  | 26 => ⟨1,-1000,6600,0,⟨-600,-4000,0⟩⟩
  | _ => ⟨1,3000,6000,0,⟨-6000,6000,0⟩⟩

def Node.e (p : Node) : ℤ := if p.origin = 0 then 0 else 1
def Node.f (p : Node) : ℤ := if p.origin = 2 then 1 else 0
def Node.m (p : Node) : ℤ := if p.origin = 1 then 1 else 0

def Node.xy (p : Node) (v h : ℝ) : V2 :=
  (p.x + p.e*(v*(1+h)) + p.f*v, p.y + p.m*(v*(1+h)) + p.rise*h)

def vertex (v h : ℝ) (i : Index) := (node i).xy v h

def Axis.form (n : Axis) (h : ℝ) (x : V2) := (n.x+n.tilt*h)*x.1+n.y*x.2

structure Score where
  c : ℤ
  d : ℤ
  v : ℤ
  w : ℤ
  z : ℤ
  deriving DecidableEq

def score (n : Axis) (p : Node) : Score :=
  ⟨n.x*p.x+n.y*p.y, n.y*p.rise+n.tilt*p.x,
   n.x*(p.e+p.f)+n.y*p.m, n.x*p.e+n.y*p.m+n.tilt*(p.e+p.f), n.tilt*p.e⟩

def Score.val (s : Score) (v h : ℝ) := s.c+s.d*h+s.v*v+s.w*(v*h)+s.z*(v*h^2)

theorem eval (n : Axis) (p : Node) (v h : ℝ) :
    n.form h (p.xy v h) = (score n p).val v h := by
  simp only [Axis.form,Node.xy,score,Score.val]
  push_cast
  ring

def Score.below (a b : Score) : Bool :=
  decide (a.c < b.c) && decide (a.d ≤ b.d) && decide (a.v ≤ b.v) &&
    decide (a.w ≤ b.w) && decide (a.z ≤ b.z)

theorem Score.lt {a b : Score} {v h : ℝ} (p : 0 ≤ v) (q : 0 ≤ h)
    (test : a.below b) : a.val v h < b.val v h := by
  simp only [below,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨c,d⟩,u⟩,w⟩,z⟩ := test
  unfold val
  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le
    (add_lt_add_of_lt_of_le (Int.cast_lt.mpr c) (mul_le_mul_of_nonneg_right (Int.cast_le.mpr d) q))
    (mul_le_mul_of_nonneg_right (Int.cast_le.mpr u) p))
    (mul_le_mul_of_nonneg_right (Int.cast_le.mpr w) (mul_nonneg p q)))
    (mul_le_mul_of_nonneg_right (Int.cast_le.mpr z) (mul_nonneg p (sq_nonneg h)))

def line (i j : Index) : Axis :=
  if i = 17 ∨ j = 17 then ⟨1,1,1⟩
  else if j = 27 then ⟨1,-1,0⟩
  else if i = 0 then ⟨3,-40,0⟩
  else if j = 16 then ⟨3,-130,0⟩
  else if i = 7 ∧ j = 9 then ⟨1,-1000,0⟩
  else ⟨0,1,0⟩

def earlier (n : Axis) (i j : Index) : Bool :=
  let a := score n (node i)
  let b := score n (node (next i))
  let c := score n (node j)
  let d := score n (node (next j))
  a.below c && a.below d && b.below c && b.below d

def pair (i j : Index) : Bool :=
  decide (j.val ≤ i.val+1) || decide (i=0 ∧ j=27) ||
    earlier (line i j) i j || earlier (line i j) j i

def corner (i : Index) : Bool :=
  let n := (node i).axis
  let u := score n (node i)
  let v := score n (node (next i))
  let w := score n (node (next (next i)))
  let r := score ⟨1,0,0⟩ (node i)
  let s := score ⟨1,0,0⟩ (node (next i))
  decide (u = v) && (u.below w || w.below u) && (r.below s || s.below r)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem corners : ∀ i, corner i = true := by decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem pairs : ∀ i j, pair i j = true := by decide

end VertexDecision.DiskSection
