module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
namespace Bloom.Spatial
noncomputable section
abbrev V := ℝ × ℝ × ℝ
def dot (a b : V) := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2
def cross (a b : V) : V :=
  (a.2.1*b.2.2-a.2.2*b.2.1, a.2.2*b.1-a.1*b.2.2, a.1*b.2.1-a.2.1*b.1)
def sq (a : V) := dot a a
def denom (w : V) (r : ℝ) := 1+r^2*sq w
def turn (w : V) (r : ℝ) (x : V) : V :=
  x + (2*r/denom w r) • cross w x + (2*r^2/denom w r) • cross w (cross w x)

theorem nonneg (a : V) : 0 ≤ sq a := by
  unfold sq dot
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
theorem denom_pos (w : V) (r : ℝ) : 0 < denom w r := by
  unfold denom
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg _) (nonneg _))

theorem sq_zero {a : V} (h : sq a = 0) : a = 0 := by
  unfold sq dot at h
  ext <;> simp <;> nlinarith [sq_nonneg a.1,sq_nonneg a.2.1,sq_nonneg a.2.2]

theorem orthogonal (a b : V) : dot (cross a b) b = 0 := by
  simp [dot,cross]; ring

theorem cross_sub (a b c : V) : cross a (b-c) = cross a b - cross a c := by
  ext <;> simp [cross] <;> ring

theorem cross_add (a b c : V) : cross a (b+c) = cross a b + cross a c := by
  ext <;> simp [cross] <;> ring

theorem cross_smul (a b : V) (t : ℝ) : cross a (t • b) = t • cross a b := by
  ext <;> simp [cross] <;> ring

theorem triple (a b : V) : cross a (cross a (cross a b)) = (-sq a) • cross a b := by
  ext <;> simp [cross,sq,dot] <;> ring

def Equation (w : V) (r : ℝ) (x y : V) := y-x = r • cross w (y+x)

theorem cayley (w : V) (r : ℝ) (x : V) : Equation w r x (turn w r x) := by
  have h := (denom_pos w r).ne'
  unfold Equation turn
  simp only [cross_add,cross_smul,triple,smul_add,smul_smul]
  generalize cross w (cross w x) = b
  generalize cross w x = a
  unfold denom at *
  ext <;> simp <;> field_simp <;> ring

theorem norm {w : V} {r : ℝ} {x y : V} (e : Equation w r x y) : sq y = sq x := by
  have m : dot (y-x) (y+x) = 0 := by
    unfold Equation at e
    rw [e]
    rw [show ∀ (s : ℝ) (a b : V), dot (s • a) b = s * dot a b from by
      intros; simp [dot]; ring,orthogonal,mul_zero]
  calc
    sq y = sq x + dot (y-x) (y+x) := by simp [sq,dot]; ring
    _ = sq x := by rw [m,add_zero]

theorem difference {w x y a b : V} {r : ℝ}
    (p : Equation w r x a) (q : Equation w r y b) :
    Equation w r (x-y) (a-b) := by
  unfold Equation at *
  rw [show a-b-(x-y) = (a-x)-(b-y) by ext <;> simp <;> ring,
    show a-b+(x-y) = (a+x)-(b+y) by ext <;> simp <;> ring,
    p,q,cross_sub,smul_sub]

theorem unique {w x a b : V} {r : ℝ} (p : Equation w r x a) (q : Equation w r x b) :
    a = b := by
  have h := norm (difference p q)
  rw [sub_self,show sq 0 = 0 by simp [sq,dot]] at h
  exact sub_eq_zero.mp (sq_zero h)

theorem isometry (w : V) (r : ℝ) (a b : V) :
    sq (turn w r a - turn w r b) = sq (a-b) := norm (difference (cayley ..) (cayley ..))

theorem injective (w : V) (r : ℝ) : Function.Injective (turn w r) := by
  intro a b h
  apply sub_eq_zero.mp
  apply sq_zero
  rw [← isometry w r,h,sub_self]
  simp [sq,dot]

theorem axis (w x : V) (h : cross w x = 0) (r : ℝ) : turn w r x = x := by
  simp [turn,h,show cross w 0 = 0 by simp [cross]]

@[simp] theorem at_zero (w x : V) : turn w 0 x = x := by simp [turn]

theorem fixed_of_twice {w x : V} {a b : ℝ} (ne : a ≠ b) (h : turn w a x = turn w b x) :
    ∀ r, turn w r x = x := by
  have u := cayley w a x
  have v := cayley w b x
  unfold Equation at v u
  rw [← h] at v
  have z : (a-b) • cross w (turn w a x + x) = 0 := by
    rw [sub_smul,← u,← v,sub_self]
  have l : cross w (turn w a x+x) = 0 := by
    have hz := congrArg (fun v : V => (a-b)⁻¹ • v) z
    simpa only [smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr ne),one_smul,smul_zero] using hz
  have same : turn w a x = x := sub_eq_zero.mp (by rw [u,l,smul_zero])
  intro r
  apply unique (cayley w r x)
  unfold Equation
  rw [same] at l
  rw [l,smul_zero,sub_self]

end
end Bloom.Spatial
end
