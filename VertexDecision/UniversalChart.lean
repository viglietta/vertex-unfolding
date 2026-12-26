import VertexDecision.UniversalSnap
import VertexDecision.UniversalReadJoint
import VertexDecision.Pickup

noncomputable section
namespace VertexDecision.Universal
open Flare Trace.Build Cap Ten.World RealSystem
open Lock (place)
open Lock.Plate (axes_place)

variable {U K R : Type} {A : Pins U K R} {C g : R → V2} {k t : ℝ}

def embed (T : Pose) (o : V2) (r : ℝ) (z : V2) : V2 :=
  o + r • place T.u T.v z

def compose (X T : Pose) (o : V2) (r : ℝ) : Pose :=
  ⟨r⁻¹ • X.view o,place X.u X.v T.u,place X.u X.v T.v,axes_place X.axes T.axes⟩

theorem compose_view (X T : Pose) (o z : V2) (r : ℝ) (pos : 0 < r) :
    X.view (embed T o r z) = r • (compose X T o r).view z := by
  apply Prod.ext <;> simp [embed,compose,Pose.view,place] <;> field_simp <;> ring

structure Chart (P : Plate A C k) (Q : Plate A C t) (T : Pose) (o : V2) (r : ℝ) : Prop where
  pos : 0 < r
  scale : k = r*t
  corners : ∀ z ∈ Q.corners, embed T o r z ∈ P.corners ∧ P.loc (embed T o r z) = Q.loc z

theorem Chart.fits {P : Plate A C k} {Q : Plate A C t} {T X : Pose} {o : V2} {r : ℝ}
    (c : Chart P Q T o r) (f : P.Fits g X) : Q.Fits g (compose X T o r) := by
  intro z hz
  have a := f _ (c.corners z hz).1
  rw [compose_view _ _ _ _ _ c.pos,(c.corners z hz).2,c.scale,mul_smul] at a
  simpa only [inv_smul_smul₀ c.pos.ne'] using congrArg (fun w : V2 => r⁻¹ • w) a

def applyAxis (X : Pose) (z : V2) := place X.u X.v z

theorem undoAxis (X T : Pose) (o : V2) (r : ℝ) (z : V2) :
    applyAxis (compose X T o r) (T.dual z) = applyAxis X z := by
  have h (v : V2) : applyAxis (compose X T o r) v =
      applyAxis X (place T.u T.v v) := by
    apply Prod.ext <;> simp [applyAxis,compose,place] <;> ring
  rw [h,T.dual_place]

theorem coeff (T : Pose) (j : Bool) :
    |(T.dual (if j then (0,1) else (1,0))).1| ≤ 1 ∧
    |(T.dual (if j then (0,1) else (1,0))).2| ≤ 1 := by
  apply unit_component
  rw [T.dual_sq]
  cases j <;> norm_num [sq2,dot2]

theorem expand (X : Pose) (z : V2) (i : Bool) :
    coord (applyAxis X z) i = z.1 * matrix X i false + z.2 * matrix X i true := by
  cases i <;> rfl

theorem recover_axis (X T : Pose) (o : V2) (r : ℝ) (i j : Bool) :
    matrix X i j =
    coord (applyAxis (compose X T o r) (T.dual (if j then (0,1) else (1,0)))) i := by
  rw [undoAxis]
  cases j <;> simp [applyAxis,place,matrix]

theorem common_frame (X Y T : Pose) (p q : V2) (r : ℝ) (ε : ℝ)
    (h : ∀ i j, 9 * |matrix (compose Y T q r) i j - matrix (compose X T p r) i j| < ε)
    (i j : Bool) : |matrix Y i j - matrix X i j| ≤ ε := by
  rw [recover_axis Y T q r,recover_axis X T p r,expand,expand]
  let a := matrix (compose Y T q r) i
  let b := matrix (compose X T p r) i
  let z := T.dual (if j then (0,1) else (1,0))
  have s : |z.1| ≤ 1 ∧ |z.2| ≤ 1 := coeff T j
  have e (k : Bool) : 9 * |a k - b k| < ε := h i k
  change |z.1 * a false + z.2 * a true - (z.1 * b false + z.2 * b true)| ≤ ε
  rw [show z.1*a false + z.2*a true - (z.1*b false + z.2*b true) =
      z.1*(a false - b false) + z.2*(a true - b true) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_of_le_one_left (abs_nonneg _) s.1)
    (mul_le_of_le_one_left (abs_nonneg _) s.2)).trans ?_
  linarith only [e false,e true,abs_nonneg (a false-b false)]

structure Splice (P Q : Plate A C k) (m : ℕ) where
  size : ℝ
  length : ℝ
  scale : ℝ
  transform : Pose
  p : V2
  q : V2
  low : Plate A C size
  high : Plate A C size
  base : Chart P low transform p scale
  tip : Chart Q high transform q scale
  rows : Joint low high m length

theorem Splice.close {P Q : Plate A C k} {m : ℕ} (a : Splice P Q m)
    {X Y : Pose} (paper : A.Copy C g) (x : P.Fits g X) (y : Q.Fits g Y) :
    ∀ i j, |matrix Y i j - matrix X i j| ≤ Distance.accuracy (m+3) :=
  common_frame X Y a.transform a.p a.q a.scale _
    (a.rows.read paper (a.base.fits x) (a.tip.fits y)).close

end VertexDecision.Universal
