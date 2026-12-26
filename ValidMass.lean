import ValidAlternative

noncomputable section
namespace Flare.Elimination
open Sections
open scoped Classical

theorem blend {s : V3 → Prop} {p q} (hp : Hull s p) (hq : Hull s q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ x, Hull s x ∧ ∀ l : Form, (a+b)*l.atPt x = a*l.atPt p+b*l.atPt q := by
  rcases ha.eq_or_lt with h|h
  · subst a
    exact ⟨q,hq,fun l => by simp⟩
  rcases hb.eq_or_lt with g|g
  · subst b
    exact ⟨p,hp,fun l => by simp⟩
  have t := add_pos h g
  refine ⟨_, Hull.between (b/(a+b)) (div_pos g t) ((div_lt_one t).mpr (by linarith)) hp hq,?_⟩
  intro l
  rw [affine]
  field_simp
  ring

def Mass (s t : V3 → Prop) (u : Form) (i : Row) :=
  ∃ (p q : V3) (a b : ℝ), Hull s p ∧ Hull t q ∧ 0 ≤ a ∧ 0 ≤ b ∧
    (i.strict = true → 0 < a*u.atPt p) ∧
    ∀ l : Form, i.eval l = a*l.atPt p - b*l.atPt q

variable {s t : V3 → Prop} {u : Form}

theorem mass_closed (nn : ∀ p, Hull s p → 0 ≤ u.atPt p) : Closed (Mass s t u) := by
  rintro x y ⟨p,q,a,b,hp,hq,ha,hb,hx,ex⟩ ⟨r,k,c,d,hr,hk,hc,hd,hy,ey⟩ m n hm hn
  have A := mul_nonneg hm.le ha
  have B := mul_nonneg hm.le hb
  have C := mul_nonneg hn.le hc
  have D := mul_nonneg hn.le hd
  obtain ⟨v,hv,ev⟩ := blend hp hr A C
  obtain ⟨z,hz,ez⟩ := blend hq hk B D
  refine ⟨v,z,_,_,hv,hz,add_nonneg A C,add_nonneg B D,?_,?_⟩
  · intro strong
    rw [ev u,mul_assoc,mul_assoc n]
    rcases Bool.or_eq_true_iff.mp strong with l|l
    · exact add_pos_of_pos_of_nonneg (mul_pos hm (hx l)) (mul_nonneg hn.le (mul_nonneg hc (nn r hr)))
    exact add_pos_of_nonneg_of_pos (mul_nonneg hm.le (mul_nonneg ha (nn p hp))) (mul_pos hn (hy l))
  · intro l
    rw [eval_mix,ex,ey,ev,ez]
    ring

theorem mass_ok (inter : ∀ p, Hull s p → Hull t p → u.atPt p = 0)
    (i : Row) (m : Mass s t u i) (z : ∀ l, i.eval l = 0) : i.strict ≠ true := by
  obtain ⟨p,q,a,b,hp,hq,_,_,k,v⟩ := m
  intro st
  have e (l : Form) : a*l.atPt p = b*l.atPt q := sub_eq_zero.mp ((v l).symm.trans (z l))
  have ab : a = b := by simpa [Form.atPt] using e ⟨0,0,0,1⟩
  subst b
  have big := k st
  have nz : a ≠ 0 := fun h => by rw [h,zero_mul] at big; exact lt_irrefl _ big
  have same (l : Form) := mul_left_cancel₀ nz (e l)
  have pq : p = q := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simpa [Form.atPt] using same ⟨1,0,0,0⟩
    · simpa [Form.atPt] using same ⟨0,1,0,0⟩
    · simpa [Form.atPt] using same ⟨0,0,1,0⟩
  subst q
  rw [inter p hp hq,mul_zero] at big
  exact lt_irrefl _ big

end Flare.Elimination
