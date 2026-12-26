module
public import Blooming.Rotation

@[expose] public section
namespace Bloom.Spatial
noncomputable section

theorem dot_turn (w : V) (r : ℝ) (a b : V) :
    dot (turn w r a) (turn w r b) = dot a b := by
  have pol (x y : V) : 2*dot x y = sq x + sq y - sq (x-y) := by simp [dot,sq]; ring
  apply mul_left_cancel₀ (two_ne_zero (α:=ℝ))
  rw [pol,pol,norm (cayley ..),norm (cayley ..),isometry]

theorem turn_diff (w : V) (r : ℝ) (a b : V) :
    turn w r a - turn w r b = turn w r (a-b) :=
  unique (difference (cayley ..) (cayley ..)) (cayley ..)

def vector (a b : V) := (1 + dot a b)⁻¹ • cross a b

theorem double_cross (a b c : V) :
    cross (cross a b) c = dot a c • b - dot b c • a := by
  ext <;> simp [cross,dot] <;> ring

theorem normal {a b : V} (u : sq a = 1) (v : sq b = 1) (h : 0 < 1 + dot a b) :
    turn (vector a b) 1 a = b := by
  apply unique (cayley ..)
  unfold Equation vector
  have comm : dot b a = dot a b := by simp [dot]; ring
  have left (x y : V) (t : ℝ) : cross (t • x) y = t • cross x y := by
    ext <;> simp [cross] <;> ring
  change dot a a = 1 at u
  change dot b b = 1 at v
  rw [one_smul,left,cross_add,double_cross,double_cross,comm,v,u]
  generalize e : dot a b = d at *
  ext <;> simp <;> field_simp <;> ring

theorem axis_of_faces {a b x : V} (u : dot a x = 0) (v : dot b x = 0) :
    cross (vector a b) x = 0 := by
  have left (y : V) (t : ℝ) : cross (t • y) x = t • cross y x := by
    ext <;> simp [cross] <;> ring
  rw [vector,left,double_cross,u,v,zero_smul,zero_smul,sub_self,smul_zero]

theorem turn_continuous (w : V) : Continuous (fun p : ℝ × V => turn w p.1 p.2) := by
  have ne (p : ℝ × V) : denom w p.1 ≠ 0 := (denom_pos _ _).ne'
  have hd : Continuous (fun p : ℝ × V => denom w p.1) := by unfold denom; fun_prop
  have sc : Continuous (fun p : ℝ × V => 2*p.1/denom w p.1) :=
    Continuous.div (by fun_prop) hd ne
  have sd : Continuous (fun p : ℝ × V => 2*p.1^2/denom w p.1) :=
    Continuous.div (by fun_prop) hd ne
  have c : Continuous (cross w) := by unfold cross; fun_prop
  exact (continuous_snd.add (sc.smul (c.comp continuous_snd))).add
    (sd.smul (c.comp (c.comp continuous_snd)))

structure Hinge where
  origin : V
  w : V

namespace Hinge
def act (h : Hinge) (t : ℝ) (p : V) := h.origin + turn h.w t (p-h.origin)

@[simp] theorem initial (h : Hinge) (p : V) : h.act 0 p = p := by
  simp [act]

theorem distance (h : Hinge) (t : ℝ) (x y : V) :
    sq (h.act t x - h.act t y) = sq (x-y) := by
  simp only [act,add_sub_add_left_eq_sub,isometry,sub_sub_sub_cancel_right]

theorem inj (h : Hinge) (t : ℝ) : Function.Injective (h.act t) := by
  intro x y e
  simp only [act,add_right_inj] at e
  exact sub_left_inj.mp (injective _ _ e)

theorem fixed (h : Hinge) {a b : ℝ} {x : V} (ne : a ≠ b) (e : h.act a x = h.act b x) :
    ∀ t, h.act t x = x := by
  simp only [act,add_right_inj] at e
  intro t
  simp [act,fixed_of_twice ne e t]

end Hinge
end
end Bloom.Spatial
end
