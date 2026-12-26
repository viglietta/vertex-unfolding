module

public import ConvexUnfolding.Polyhedron.Seed.CircuitPattern
public import ConvexUnfolding.Polyhedron.Seed.MacroPointwisePrimitives

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Literal operation-order patterns for each fixed macro geometric primitive. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroPrimitivePatterns
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionB.RationalCircuitIdentities
open ConvexUnfolding.SectionC.CircuitPattern
open ConvexUnfolding.SectionC.MacroPointwisePrimitives

theorem pconst (u : Rat) (V : Nat → Rat) (q : Rat) : (Pattern.constant q).value u V=q := rfl
 theorem patom (u : Rat) (V : Nat → Rat) (i : Nat) : (Pattern.atom i).value u V=V i := rfl
 theorem pparam (u : Rat) (V : Nat → Rat) : Pattern.parameter.value u V=u := rfl
 theorem pneg (u : Rat) (V : Nat → Rat) (a : Pattern) : (-a).value u V= -a.value u V := rfl
 theorem padd (u : Rat) (V : Nat → Rat) (a b : Pattern) : (a+b).value u V=a.value u V+b.value u V := rfl
 theorem pmul (u : Rat) (V : Nat → Rat) (a b : Pattern) : (a*b).value u V=a.value u V*b.value u V := rfl
 theorem psub (u : Rat) (V : Nat → Rat) (a b : Pattern) : (a-b).value u V=a.value u V-b.value u V := by
  change a.value u V + -b.value u V=a.value u V-b.value u V
  grind
 theorem pdiv (u : Rat) (V : Nat → Rat) (a b : Pattern) : (a/b).value u V=a.value u V/b.value u V := by
  change a.value u V*(1/b.value u V)=a.value u V/b.value u V
  grind
 theorem pzero (u : Rat) (V : Nat → Rat) : (0:Pattern).value u V=0 := rfl
 theorem pone (u : Rat) (V : Nat → Rat) : (1:Pattern).value u V=1 := rfl
 theorem ptwo (u : Rat) (V : Nat → Rat) : (2:Pattern).value u V=2 := rfl
 theorem pfour (u : Rat) (V : Nat → Rat) : (4:Pattern).value u V=4 := rfl

def rootPattern (x y : Rat) : P3 :=
  ⟨Pattern.parameter*0+Pattern.constant x,Pattern.parameter*0+Pattern.constant y,Pattern.parameter*0⟩
def verticalPattern : P3 := ⟨Pattern.parameter*0,Pattern.parameter*0,Pattern.parameter*0+1⟩
def differencePattern (p q : Registers) : P3 :=
  ⟨(atoms p).x-(atoms q).x,(atoms p).y-(atoms q).y,(atoms p).z-(atoms q).z⟩

theorem root_value (u : Rat) (V : Nat → Rat) (x y : Rat) : (rootPattern x y).value u V=⟨x,y,0⟩ := by
  apply q3_ext <;> simp only [rootPattern,P3.value,padd,pmul,pparam,pzero,pconst] <;> grind
 theorem vertical_value (u : Rat) (V : Nat → Rat) : verticalPattern.value u V=⟨0,0,1⟩ := by
  apply q3_ext <;> simp only [verticalPattern,P3.value,padd,pmul,pparam,pzero,pone] <;> grind
 theorem difference_value (u : Rat) (V : Nat → Rat) (p q : Registers) :
    (differencePattern p q).value u V=sub3 (vector V p) (vector V q) := by
  apply q3_ext <;> simp only [differencePattern,P3.value,atoms,psub,patom,sub3,vector]

/-- The coefficient-side swap reflects Python's actual reflected-multiplication
method when the horizontal coefficients are plain rational constants. -/
def horizontalPattern (gx gy q : Pattern) (swap : Bool) : P3 :=
  let u := Pattern.parameter
  let factor := 1-u*q/4
  let z := u*q*factor*factor/4
  let nx := if swap then factor*gx else gx*factor
  let ny := if swap then factor*gy else gy*factor
  ⟨nx/(z+1),ny/(z+1),(1-z)/(z+1)⟩

theorem horizontal_value (u : Rat) (V : Nat → Rat) (gx gy q : Pattern) (swap : Bool) :
    (horizontalPattern gx gy q swap).value u V=
      horizontalNormal u (gx.value u V) (gy.value u V) (q.value u V)
        (1-u*q.value u V/4) := by
  cases swap <;> apply q3_ext <;>
    simp only [horizontalPattern,Bool.false_eq_true,ite_false,ite_true,P3.value,
      pdiv,padd,psub,pmul,pone,pparam,pfour,horizontalNormal] <;> grind

def rotationPattern (e n : Registers) (t : Nat) : P3 :=
  let edge := atoms e
  let seed := atoms n
  let u := Pattern.parameter
  let T := Pattern.atom t
  let q := edge.x*edge.x+edge.y*edge.y+u*edge.z*edge.z
  let mx := edge.y*seed.z-u*edge.z*seed.y
  let my := u*edge.z*seed.x-edge.x*seed.z
  let mz := edge.x*seed.y-edge.y*seed.x
  let z := q*u*T*T
  ⟨((1-z)*seed.x+(T*2)*mx)/(z+1),((1-z)*seed.y+(T*2)*my)/(z+1),
    ((1-z)*seed.z+(u*2)*T*mz)/(z+1)⟩

theorem rotation_value (u : Rat) (V : Nat → Rat) (e n : Registers) (t : Nat) :
    (rotationPattern e n t).value u V=rotationNormal u (vector V e) (vector V n) (V t) := by
  apply q3_ext <;>
    simp only [rotationPattern,P3.value,atoms,pdiv,padd,psub,pmul,pone,ptwo,pparam,patom,
      rotationNormal,vector] <;> grind

def heightPattern (n : Registers) (x y : Rat) : P3 :=
  let N := atoms n
  ⟨Pattern.parameter*0+Pattern.constant x,Pattern.parameter*0+Pattern.constant y,
    -(N.x*Pattern.constant x+N.y*Pattern.constant y)/N.z⟩

theorem height_value (u : Rat) (V : Nat → Rat) (n : Registers) (x y : Rat) :
    (heightPattern n x y).value u V=heightPoint (vector V n) x y := by
  apply q3_ext <;>
    simp only [heightPattern,P3.value,atoms,pdiv,padd,pneg,pmul,pzero,pparam,patom,pconst,
      heightPoint,vector] <;> grind

def rimPattern (n a : Registers) (x : Nat) : P3 :=
  let N := atoms n
  let A := atoms a
  let X := Pattern.atom x
  ⟨X,A.y+(N.z-N.x*(X-A.x))/N.y,Pattern.parameter*0+Pattern.constant (-1)⟩

theorem rim_value (u : Rat) (V : Nat → Rat) (n a : Registers) (x : Nat) :
    (rimPattern n a x).value u V=rimPoint (vector V n) (vector V a) (V x) := by
  apply q3_ext <;>
    simp only [rimPattern,P3.value,atoms,pdiv,padd,psub,pmul,pzero,pparam,patom,pconst,
      rimPoint,vector] <;> grind

def intersectionPattern (n a m b : Registers) (outx : Nat) : P3 :=
  let N := atoms n
  let A := atoms a
  let M := atoms m
  let B := atoms b
  let r := N.z+((N.x*A.x+0)+N.y*A.y)+N.z*A.z
  let t := M.z+((M.x*B.x+0)+M.y*B.y)+M.z*B.z
  let d := N.x*M.y-N.y*M.x
  ⟨(r*M.y-N.y*t)/d,(N.x*t-r*M.x)/d,Pattern.atom outx*0+Pattern.constant (-1)⟩

theorem intersection_value (u : Rat) (V : Nat → Rat) (n a m b : Registers) (outx : Nat) :
    (intersectionPattern n a m b outx).value u V=
      rimIntersection (vector V n) (vector V a) (vector V m) (vector V b) := by
  apply q3_ext <;>
    simp only [intersectionPattern,P3.value,atoms,pdiv,padd,psub,pmul,pzero,patom,pconst,
      rimIntersection,vector] <;> grind

def reflectedPointPattern (p : Registers) : P3 :=
  ⟨(atoms p).x,(atoms p).y,Pattern.constant (-2)-(atoms p).z⟩
def reflectedNormalPattern (n : Registers) : P3 :=
  ⟨(atoms n).x,(atoms n).y,-(atoms n).z⟩

theorem reflectedPoint_value (u : Rat) (V : Nat → Rat) (p : Registers) :
    (reflectedPointPattern p).value u V=reflectedPoint (vector V p) := by
  apply q3_ext <;> simp only [reflectedPointPattern,P3.value,atoms,psub,pconst,patom,reflectedPoint,vector]
 theorem reflectedNormal_value (u : Rat) (V : Nat → Rat) (n : Registers) :
    (reflectedNormalPattern n).value u V=reflectedNormal (vector V n) := by
  apply q3_ext <;> simp only [reflectedNormalPattern,P3.value,atoms,pneg,patom,reflectedNormal,vector]

def rootRegisterPattern (x y : Nat) : P3 :=
  ⟨Pattern.parameter*0+Pattern.atom x,Pattern.parameter*0+Pattern.atom y,Pattern.parameter*0⟩

theorem rootRegister_value (u : Rat) (V : Nat → Rat) (x y : Nat) :
    (rootRegisterPattern x y).value u V=⟨V x,V y,0⟩ := by
  apply q3_ext <;> simp only [rootRegisterPattern,P3.value,padd,pmul,pparam,pzero,patom] <;> grind

def heightRegisterPattern (n : Registers) (x y : Nat) : P3 :=
  let N := atoms n
  ⟨Pattern.parameter*0+Pattern.atom x,Pattern.parameter*0+Pattern.atom y,
    -(N.x*Pattern.atom x+N.y*Pattern.atom y)/N.z⟩

theorem heightRegister_value (u : Rat) (V : Nat → Rat) (n : Registers) (x y : Nat) :
    (heightRegisterPattern n x y).value u V=heightPoint (vector V n) (V x) (V y) := by
  apply q3_ext <;>
    simp only [heightRegisterPattern,P3.value,atoms,pdiv,padd,pneg,pmul,pzero,pparam,patom,
      heightPoint,vector] <;> grind

end ConvexUnfolding.SectionC.MacroPrimitivePatterns
