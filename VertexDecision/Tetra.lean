import VertexDecision.Patch
import VertexDecision.Nudge
import Flare.Surface

noncomputable section
namespace VertexDecision.Cap.Patch
open Flare Flare.Sections

def plane (a b c : V3) : Form :=
  let u := b-a
  let v := c-a
  let x := u.2.1*v.2.2-u.2.2*v.2.1
  let y := u.2.2*v.1-u.1*v.2.2
  let z := u.1*v.2.1-u.2.1*v.1
  ⟨x,y,z,-(x*a.1+y*a.2.1+z*a.2.2)⟩

@[simp] theorem plane_left (a b c : V3) : (plane a b c).atPt a = 0 := by
  simp [plane,Form.atPt]

@[simp] theorem plane_mid (a b c : V3) : (plane a b c).atPt b = 0 := by
  simp [plane,Form.atPt]; ring

@[simp] theorem plane_right (a b c : V3) : (plane a b c).atPt c = 0 := by
  simp [plane,Form.atPt]; ring

theorem plane_cycle (a b c d : V3) : (plane b c d).atPt a = -(plane a b c).atPt d := by
  simp [plane,Form.atPt]; ring

def above (a b c : V3) (p : V2) (z : ℝ) :=
  let t := plane a b c
  (p.1,p.2,z - t.atPt (p.1,p.2,0)/t.c)

theorem above_off {a b c : V3} (h : (plane a b c).c ≠ 0)
    (p : V2) {z : ℝ} (pos : 0 < z) :
    (plane a b c).atPt (above a b c p z) ≠ 0 := by
  let l := plane a b c
  have k : l.atPt (above a b c p z) = l.c * z := by
    change l.atPt (p.1,p.2,z - l.atPt (p.1,p.2,0)/l.c) = l.c*z
    have e : l.c ≠ 0 := h
    simp only [Form.atPt]
    field_simp
    ring
  exact k.symm ▸ mul_ne_zero h pos.ne'

def ratio (l : Form) (r : ℝ) : Form := ⟨l.a/r,l.b/r,l.c/r,l.d/r⟩
def total (l m n : Form) (r : ℝ) : Form :=
  ⟨l.a + m.a + n.a,l.b + m.b + n.b,l.c + m.c + n.c,l.d + m.d + n.d - r⟩

@[simp] theorem ratio_eval (l : Form) (r : ℝ) (x : V3) :
    (ratio l r).atPt x = l.atPt x / r := by
  simp [ratio,Form.atPt]; ring

@[simp] theorem total_eval (l m n : Form) (r : ℝ) (x : V3) :
    (total l m n r).atPt x = l.atPt x + m.atPt x + n.atPt x - r := by
  simp [total,Form.atPt]; ring

def coord (a b c d : V3) := ratio (plane b c d) ((plane b c d).atPt a)

structure Frame where
  A : V3
  B : V3
  C : V3
  D : V3
  off : (plane A B C).atPt D ≠ 0

namespace Frame
variable (f : Frame)

def alpha := coord f.A f.B f.C f.D
def beta := coord f.B f.C f.D f.A
def gamma := coord f.C f.D f.A f.B
def delta := coord f.D f.A f.B f.C

theorem offA : (plane f.B f.C f.D).atPt f.A ≠ 0 := by
  rw [plane_cycle]
  exact neg_ne_zero.mpr f.off

theorem offB : (plane f.C f.D f.A).atPt f.B ≠ 0 := by
  rw [plane_cycle]
  exact neg_ne_zero.mpr f.offA

theorem offC : (plane f.D f.A f.B).atPt f.C ≠ 0 := by
  rw [plane_cycle]
  exact neg_ne_zero.mpr f.offB

@[simp] theorem alphaA : f.alpha.atPt f.A = 1 := by simp [alpha,coord,f.offA]
@[simp] theorem alphaB : f.alpha.atPt f.B = 0 := by simp [alpha,coord]
@[simp] theorem alphaC : f.alpha.atPt f.C = 0 := by simp [alpha,coord]
@[simp] theorem alphaD : f.alpha.atPt f.D = 0 := by simp [alpha,coord]
@[simp] theorem betaA : f.beta.atPt f.A = 0 := by simp [beta,coord]
@[simp] theorem betaB : f.beta.atPt f.B = 1 := by simp [beta,coord,f.offB]
@[simp] theorem betaC : f.beta.atPt f.C = 0 := by simp [beta,coord]
@[simp] theorem betaD : f.beta.atPt f.D = 0 := by simp [beta,coord]
@[simp] theorem gammaA : f.gamma.atPt f.A = 0 := by simp [gamma,coord]
@[simp] theorem gammaB : f.gamma.atPt f.B = 0 := by simp [gamma,coord]
@[simp] theorem gammaC : f.gamma.atPt f.C = 1 := by simp [gamma,coord,f.offC]
@[simp] theorem gammaD : f.gamma.atPt f.D = 0 := by simp [gamma,coord]
@[simp] theorem deltaA : f.delta.atPt f.A = 0 := by simp [delta,coord]
@[simp] theorem deltaB : f.delta.atPt f.B = 0 := by simp [delta,coord]
@[simp] theorem deltaC : f.delta.atPt f.C = 0 := by simp [delta,coord]
@[simp] theorem deltaD : f.delta.atPt f.D = 1 := by simp [delta,coord,f.off]

end Frame

def mix (p q : V3) (t : ℝ) := (1-t) • p + t • q

theorem mix_eval (l : Form) (p q : V3) (t : ℝ) :
    l.atPt (mix p q t) = (1-t)*l.atPt p + t*l.atPt q := affine l p q t

structure Depth where
  val : ℝ
  lo : 0 < val
  hi : val < 1

theorem Depth.inv (u : Depth) : 1 < 1/u.val := (one_lt_div u.lo).mpr u.hi

theorem Depth.rest (u : Depth) : 0 < 1-u.val := sub_pos.mpr u.hi

structure Cuts where
  u : Depth
  v : Depth
  w : Depth
  x : Depth
  y : Depth
  z : Depth

abbrev Knot := Fin 3 ⊕ Row

namespace Frame
variable (f : Frame) (t : Cuts)

def U := mix f.D f.A t.u.val
def V := mix f.D f.B t.v.val
def W := mix f.D f.C t.w.val
def X := mix (f.W t) (f.U t) t.x.val
def Y := mix (f.W t) (f.V t) t.y.val
def Z := mix (f.W t) f.C t.z.val

def raw : Knot → V3
  | .inl 0 => f.A
  | .inl 1 => f.B
  | .inl 2 => f.C
  | .inr 0 => f.X t
  | .inr 1 => f.U t
  | .inr 2 => f.Z t
  | .inr 3 => f.V t
  | .inr 4 => f.Y t

def firstCut :=
  total (ratio f.alpha t.u.val) (ratio f.beta t.v.val) (ratio f.gamma t.w.val) 1

def lastCut :=
  total (ratio f.alpha (t.u.val*t.x.val)) (ratio f.beta (t.v.val*t.y.val))
    (ratio (f.firstCut t) ((1/t.w.val-1)*t.z.val)) 1

def wall : Fin 6 → Form
  | 0 => f.beta
  | 1 => f.gamma
  | 2 => f.alpha
  | 3 => f.firstCut t
  | 4 => f.lastCut t
  | 5 => f.delta

end Frame

end VertexDecision.Cap.Patch
