import VertexDecision.DistanceTerm

noncomputable section
namespace VertexDecision.RealSystem.Circuit
open ETR
variable {A : Type} {x : A → ℝ} {l b : ℕ}

def Basic : Formula A → Prop
  | .const _ | .eq _ _ | .le _ _ => True
  | .and u v => Basic u ∧ Basic v
  | _ => False

def Weak : Formula A → Prop
  | .lt _ _ => False
  | .and u v | .or u v => Weak u ∧ Weak v
  | _ => True

theorem true_branch (t : Formula A) (weak : Weak t) (ok : bits l t) (yes : t.eval x) :
    ∃ u : Formula A, Basic u ∧ bits l u ∧ u.size ≤ t.size ∧ u.eval x ∧
      (∀ y, u.eval y → t.eval y) := by
  induction t with
  | const v => exact ⟨.const v,trivial,ok,le_rfl,yes,fun _ h => h⟩
  | eq a v => exact ⟨.eq a v,trivial,ok,le_rfl,yes,fun _ h => h⟩
  | le a v => exact ⟨.le a v,trivial,ok,le_rfl,yes,fun _ h => h⟩
  | lt _ _ => exact False.elim weak
  | and a b ia ib =>
    obtain ⟨u,p,q,r,s,w⟩ := ia weak.1 ok.1 yes.1
    obtain ⟨v,d,e,f,g,h⟩ := ib weak.2 ok.2 yes.2
    exact ⟨.and u v,⟨p,d⟩,⟨q,e⟩,by simp only [Formula.size]; omega,
      ⟨s,g⟩,fun y k => ⟨w y k.1,h y k.2⟩⟩
  | or a b ia ib =>
    rcases yes with h|h
    · obtain ⟨u,p,q,r,s,w⟩ := ia weak.1 ok.1 h
      exact ⟨u,p,q,by simp only [Formula.size]; omega,s,fun y k => .inl (w y k)⟩
    obtain ⟨u,p,q,r,s,w⟩ := ib weak.2 ok.2 h
    exact ⟨u,p,q,by simp only [Formula.size]; omega,s,fun y k => .inr (w y k)⟩

theorem Limited.square_zero {c : Circuit A} {B : ℝ} (h : c.Limited x 0 B) :
    (c.unary .mul).Limited x 0 B := by
  simpa only [Op.eval,mul_zero] using h.unary .mul (by rw [Op.eval,mul_zero]; exact h.1)

theorem limited_test (t : Formula A) (basic : Basic t) (ok : bits l t) (yes : t.eval x)
    (bound : Bounded x (2^b)) : (test t).Limited x 0 (ceiling (b+l+1) t.size) := by
  induction t with
  | const v =>
    change v = true at yes
    subst v
    exact limited_zero (zero_le_one.trans ceiling_one)
  | lt _ _ | or _ _ _ _ => exact False.elim basic
  | eq a v =>
    have c := Limited.combine .sub (by omega) (limited_term a ok.1 bound) (limited_term v ok.2 bound)
    change a.eval x = v.eval x at yes
    rw [Op.eval,yes,sub_self] at c
    exact c
  | and a v ia iv =>
    have c := Limited.combine .add (by omega) (ia basic.1 ok.1 yes.1).square_zero
      (iv basic.2 ok.2 yes.2).square_zero
    rw [Op.eval,add_zero] at c
    exact c
  | le a v =>
    let B := ceiling (b+l+1) (a.size+v.size+1)
    have ha := limited_term a ok.1 bound
    have hv := limited_term v ok.2 bound
    have pa : (term a).Limited x (a.eval x) B := ha.weaken (ceiling_le (by omega))
    have pv : (term v).Limited x (v.eval x) B := hv.weaken (ceiling_le (by omega))
    change a.eval x ≤ v.eval x at yes
    let s := Real.sqrt (v.eval x - a.eval x)
    have sqr : s*s = v.eval x - a.eval x := by
      rw [← sq]; exact Real.sq_sqrt (sub_nonneg.mpr yes)
    have room : |v.eval x - a.eval x| ≤ B :=
      (abs_sub _ _).trans ((add_le_add hv.1 ha.1).trans
        ((add_comm _ _).le.trans (ceiling_sum (by omega))))
    have small : |s| ≤ B := by
      have h : 1 ≤ B := ceiling_one
      have e := (le_abs_self _).trans room
      rw [abs_le]
      constructor <;> nlinarith only [sqr,h,e]
    have root := (limited_choose (x:=x) small).unary .mul (by rw [Op.eval,sqr]; exact room)
    have sub : a.eval x + s*s = v.eval x := by rw [sqr]; ring
    have first := pa.binary root .add (by rw [Op.eval,Op.eval,sub]; exact pv.1)
    rw [Op.eval,Op.eval,sub] at first
    have last := first.binary pv .sub (by
      rw [Op.eval,sub_self,abs_zero]; exact zero_le_one.trans ceiling_one)
    rw [Op.eval,sub_self] at last
    exact last

end VertexDecision.RealSystem.Circuit
