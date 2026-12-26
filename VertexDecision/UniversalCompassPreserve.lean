import VertexDecision.UniversalCompassSlack

noncomputable section
namespace VertexDecision.Universal.Compass
open Flare Tilt VertexDecision.Dyadic SmallRoot
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 16384
set_option Elab.async false

open Cap Cap.Pins Branches

variable {U K R : Type} {A : Pins U K R} {P : A.Ancestry}
    {C M : R → P2} {w : U → ℝ}

def quarter (p : P2) : P2 := (p.2,-p.1)
def signed (b : Bool) (p : P2) : P2 := if b then -p else p
def place (C : R → P2) (b : Bool) (t : ℝ) (x : R) := spin t (real2 (signed b (C x)))
def testSet (C : R → P2) (c : ℚ) := c = 0 ∨ ∃ x y i j, c = limit C x y i j

def contains (C : R → P2) (l : Finset Expr) :=
  ∀ x y (c : ℚ), testSet C c →
    let p := C x - C y
    Packed l p.1 p.2 c ∧ Packed l p.2 (-p.1) c

variable {l : Finset Expr} {t y : ℝ} {b : Bool}

theorem read_diff (C : R → P2) (b : Bool) (t : ℝ) (i j : R) :
    readX (signed b (C i - C j)) t = (place C b t i).1 - (place C b t j).1 ∧
    readX (quarter (signed b (C i - C j))) t = (place C b t i).2 - (place C b t j).2 := by
  cases b <;> simp [place,readX,spin,real2,signed,quarter] <;> constructor <;> ring

theorem both (a : contains C l) (i j : R) (b : Bool) {c : ℚ} (e : testSet C c) :
    let p := signed b (C i - C j)
    Packed l p.1 p.2 c ∧ Packed l p.2 (-p.1) c := by
  cases b
  · exact a i j c e
  simp only [signed,ite_true,neg_sub]
  exact a j i c e

theorem less (a : contains C l) (ok : clear l t y) {i j : R}
    (v : (place C b t i).1 < (place C b t j).1) :
    (place C b y i).1 < (place C b y j).1 := by
  have h := (both a i j b (c:=0) (.inl rfl)).1
  have p := preserve ok h (by simp)
  simp only [Prod.mk.eta,Rat.cast_zero,Real.sqrt_zero,(read_diff C b _ i j).1] at p
  exact sub_neg.mp (p (sub_neg.mpr v))

theorem below (a : contains C l) (ok : clear l t y) {i j : R}
    (v : (place C b t i).2 < (place C b t j).2) :
    (place C b y i).2 < (place C b y j).2 := by
  have h := (both a i j b (c:=0) (.inl rfl)).2
  have p := preserve ok h (by simp)
  simp only [←quarter.eq_def,Rat.cast_zero,Real.sqrt_zero,(read_diff C b _ i j).2] at p
  exact sub_neg.mp (p (sub_neg.mpr v))

theorem smaller (a : contains C l) (ok : clear l t y) (i j x z u v : R)
    (h : |(place C b t i).1-(place C b t j).1| ^ 2 < (limit C x z u v:ℝ)) :
    |(place C b y i).1-(place C b y j).1| ^ 2 < (limit C x z u v:ℝ) := by
  have pos := limit_pos C x z u v
  have test (i j : R) := preserve ok
    (both a i j b (.inr ⟨x,z,u,v,rfl⟩)).1 pos
  simp only [Prod.mk.eta,(read_diff C b _ _ _).1] at test
  have k := abs_lt.mp ((Real.lt_sqrt (abs_nonneg _)).mpr h)
  refine (Real.lt_sqrt (abs_nonneg _)).mp (abs_lt.mpr ⟨?_,test i j k.2⟩)
  linarith only [test j i (by linarith only [k.1])]

end VertexDecision.Universal.Compass
