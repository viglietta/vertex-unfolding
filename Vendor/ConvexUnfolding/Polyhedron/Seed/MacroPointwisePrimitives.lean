module

public import ConvexUnfolding.Polyhedron.PointwiseSpatialArea

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Ordinary-parameter geometry of the fixed macro's actual construction primitives. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroPointwisePrimitives
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities

/-- The unscaled plane incidence used by the macro coordinate convention. -/
def Tangent (n p q : Q3) : Prop := dot3 (sub3 q p) n=0

theorem tangent_refl (n p : Q3) : Tangent n p p := by unfold Tangent dot3 sub3; grind
 theorem tangent_symm (n p q : Q3) (h : Tangent n p q) : Tangent n q p := by
  unfold Tangent dot3 sub3 at *; grind
 theorem tangent_trans (n p q r : Q3) (hp : Tangent n p q) (hq : Tangent n q r) : Tangent n p r := by
  unfold Tangent dot3 sub3 at *; grind
 theorem tangent_common (n a p q : Q3) (hp : Tangent n a p) (hq : Tangent n a q) : Tangent n p q :=
  tangent_trans n p a q (tangent_symm n a p hp) hq

def horizontalNormal (u gx gy q factor : Rat) : Q3 :=
  let z := u*q*factor*factor/4
  ⟨gx*factor/(1+z),gy*factor/(1+z),(1-z)/(1+z)⟩

theorem horizontal_denominator (s gx gy factor : Rat) :
    1+(s*s)*(gx*gx+gy*gy)*factor*factor/4≠0 := by
  have h := normalCircle_denominator ⟨gx,gy,0⟩ (s*factor/2)
  unfold sq3 dot3 at h
  grind

theorem horizontal_unit (s gx gy q factor : Rat) (hq : q=gx*gx+gy*gy) :
    sq3 (physicalNormal s (horizontalNormal (s*s) gx gy q factor))=1 := by
  subst q
  have h := source_plane_unit (s*s) gx gy factor (horizontal_denominator s gx gy factor)
  unfold sq3 physicalNormal horizontalNormal dot3
  dsimp only at h
  grind

theorem horizontal_tangent (u gx gy q factor : Rat) (p r : Q3)
    (hp : p.z=0) (hr : r.z=0) (hg : gx*(r.x-p.x)+gy*(r.y-p.y)=0) :
    Tangent (horizontalNormal u gx gy q factor) p r := by
  unfold Tangent horizontalNormal dot3 sub3
  simp only [Rat.div_def]
  grind

def rotationNormal (u : Rat) (edge seed : Q3) (T : Rat) : Q3 :=
  let q := edge.x*edge.x+edge.y*edge.y+u*edge.z*edge.z
  let mx := edge.y*seed.z-u*edge.z*seed.y
  let my := u*edge.z*seed.x-edge.x*seed.z
  let mz := edge.x*seed.y-edge.y*seed.x
  let z := q*u*T*T
  ⟨((1-z)*seed.x+2*T*mx)/(1+z),((1-z)*seed.y+2*T*my)/(1+z),
    ((1-z)*seed.z+2*u*T*mz)/(1+z)⟩

theorem rotation_eq (u : Rat) (edge seed : Q3) (T : Rat) :
    rotationNormal u edge seed T=stellarSide u edge seed 1 T := by
  apply q3_ext <;> unfold rotationNormal stellarSide <;> grind

/-- Circle steps preserve the exact unscaled incidence even at squeeze zero;
no vertical-normal nonzero premise is needed for this rotation identity. -/
theorem rotation_incidence (u : Rat) (edge seed : Q3) (T : Rat) (ht : dot3 edge seed=0) :
    dot3 edge (rotationNormal u edge seed T)=0 := by
  unfold rotationNormal dot3 at *
  simp only [Rat.div_def]
  grind

theorem rotation_unit (s : Rat) (edge seed : Q3) (T : Rat)
    (hu : sq3 (physicalNormal s seed)=1) (ht : dot3 edge seed=0) :
    sq3 (physicalNormal s (rotationNormal (s*s) edge seed T))=1 := by
  rewrite [rotation_eq]
  exact stellarSide_unit s edge seed 1 T hu
    (PointwiseStellarAlgebra.physical_scaled_incidence s edge seed ht)

def heightPoint (n : Q3) (x y : Rat) : Q3 := ⟨x,y,-(n.x*x+n.y*y)/n.z⟩

theorem heightPoint_tangent (n : Q3) (x y : Rat) (hn : n.z≠0) :
    Tangent n ⟨0,0,0⟩ (heightPoint n x y) := by
  unfold Tangent heightPoint dot3 sub3
  grind

def rimPoint (n a : Q3) (x : Rat) : Q3 :=
  ⟨x,a.y+(n.z-n.x*(x-a.x))/n.y,-1⟩

theorem rimPoint_tangent (n a : Q3) (x : Rat) (ha : a.z=0) (hn : n.y≠0) :
    Tangent n a (rimPoint n a x) := by
  unfold Tangent rimPoint dot3 sub3
  grind

def rimIntersection (n a m b : Q3) : Q3 :=
  let r := n.z+(n.x*a.x+n.y*a.y)+n.z*a.z
  let t := m.z+(m.x*b.x+m.y*b.y)+m.z*b.z
  let d := n.x*m.y-n.y*m.x
  ⟨(r*m.y-n.y*t)/d,(n.x*t-r*m.x)/d,-1⟩

theorem intersection_tangent (n a m b : Q3) (hd : n.x*m.y-n.y*m.x≠0) :
    Tangent n a (rimIntersection n a m b) ∧ Tangent m b (rimIntersection n a m b) := by
  constructor <;> unfold Tangent rimIntersection dot3 sub3 <;> grind

def reflectedPoint (p : Q3) : Q3 := ⟨p.x,p.y,-2-p.z⟩
def reflectedNormal (n : Q3) : Q3 := ⟨n.x,n.y,-n.z⟩

theorem reflected_unit (s : Rat) (n : Q3) (hu : sq3 (physicalNormal s n)=1) :
    sq3 (physicalNormal s (reflectedNormal n))=1 := by
  unfold sq3 physicalNormal reflectedNormal dot3 at *
  grind

theorem reflected_tangent (n p q : Q3) (ht : Tangent n p q) :
    Tangent (reflectedNormal n) (reflectedPoint p) (reflectedPoint q) := by
  unfold Tangent reflectedNormal reflectedPoint dot3 sub3 at *
  grind

theorem reflected_rim (p : Q3) (hp : p.z= -1) : reflectedPoint p=p := by
  apply q3_ext <;> unfold reflectedPoint <;> grind

end ConvexUnfolding.SectionC.MacroPointwisePrimitives
