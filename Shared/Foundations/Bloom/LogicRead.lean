import Bloom.LogicWeight

namespace Bloom.Logic
variable {m : Nat} {A : Type} {t : Test m A}

private theorem cmp (d x c b : Int) (lo : -d < c) (hi : c < d) (bit : 0 ≤ b ∧ b ≤ 1) :
    (0 ≤ 8*(d*x+c)+2*b+1 ↔ 0 < x ∨ x = 0 ∧ 0 ≤ c) ∧
    (0 ≤ 8*(d*x+c)+2*b-1 ↔ 0 < x ∨ x = 0 ∧ (0 < c ∨ (c = 0 ∧ b = 1))) := by
  have p : 0 ≤ d := by omega
  by_cases a : 0 < x
  · have h := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ x) p
    rw [Int.mul_one] at h
    omega
  by_cases e : x = 0
  · subst x; rw [Int.mul_zero]; omega
  have h := Int.mul_le_mul_of_nonneg_left (by omega : x ≤ -1) p
  rw [Int.mul_neg,Int.mul_one] at h
  omega

theorem bit_range (a : Bool) : 0 ≤ bit a ∧ bit a ≤ 1 := by cases a <;> decide

theorem bit_true (a : Bool) : bit a = 1 ↔ a = true := by cases a <;> decide

def Row (t : Test m A) (b : State m A) : Prop :=
  if b.z then
    (imb b.X = 0 ∧ imb b.Y = 0 ∧ t.T ≤ ell t b) ∨ (imb b.X = 1 ∧ imb b.Y = 0)
  else
    (imb b.X = 0 ∧ imb b.Y = 0 ∧ ell t b ≤ t.T) ∨ (imb b.X = 0 ∧ imb b.Y = -1)

variable (h : Bounds t)
include h

private theorem minor (b : State m A) :
    2*(K t : Int) < fifth t ∧ ell t b ≤ K t ∧ t.T ≤ K t := by
  have := fifth_scale t
  exact ⟨by have := h.pos; have := h.limit; omega,ell_le t b,h.limit⟩

theorem ordinary_iff (b : State m A) : Ordinary t b ↔ Row t b := by
  obtain ⟨large,le,tk⟩ := minor h b
  let d := fifth t
  have big' : 2*(K t : Int) < d := large
  unfold Ordinary
  rw [(middle h b).1, ← Int.sub_nonneg (a := low t b), ← Int.sub_nonneg (a := Um t)]
  have lo : low t b - Lm t =
      8*(d*(4*imb b.X+5*imb b.Y-5*bit b.z+5) +
        (ell t b - K t * bit b.z + (K t : Int) - t.T)) + 2*bit (b.X (t.first,true))+1 := by
    unfold low Lm M d
    grind
  have hi : Um t - high t b =
      8*(d*(-(6*imb b.X+5*imb b.Y-6*bit b.z)) +
        ((t.T : Int)-ell t b + K t*bit b.z)) + 2*bit (b.Y (t.second,true))+1 := by
    unfold high Um d
    grind
  rw [lo,hi]
  cases z : b.z
  · simp only [Row,z,show bit false = 0 from rfl,Bool.false_eq_true,ite_false,Int.mul_zero]
    rw [(cmp d _ _ _ (by omega) (by omega) (bit_range _)).1,
        (cmp d _ _ _ (by omega) (by omega) (bit_range _)).1]
    by_cases gap : 0 ≤ imb b.X + imb b.Y <;> omega
  · simp only [Row,z,show bit true = 1 from rfl,ite_true,Int.mul_one]
    rw [(cmp d _ _ _ (by omega) (by omega) (bit_range _)).1,
        (cmp d _ _ _ (by omega) (by omega) (bit_range _)).1]
    by_cases gap : 1 ≤ imb b.X + imb b.Y <;> omega

theorem entry_iff (b : State m A) : Entry t b ↔
    b.z = false ∧ imb b.X = 0 ∧ imb b.Y = 0 ∧ ell t b = t.T ∧ b.X (t.first,true) = true := by
  have eq : Entry t b ↔ Row t b ∧ Le t ≤ low t b :=
    ⟨fun p => ⟨(ordinary_iff h b).mp (entry_ordinary p),p.1⟩,
      fun p => ⟨p.2,((ordinary_iff h b).mpr p.1).2⟩⟩
  obtain ⟨d,e,k⟩ := minor h b
  rw [eq,Row,Le,low,← bit_true (b.X (t.first,true))]
  have lim := bit_range (b.X (t.first,true))
  cases z : b.z <;> simp only [show bit true = 1 from rfl,show bit false = 0 from rfl,
      ite_true,Bool.false_eq_true,Bool.true_eq_false,ite_false,Int.mul_zero,Int.mul_one]
  all_goals
    constructor
    · rintro ⟨(⟨x,y,r⟩ | ⟨x,y⟩),p⟩
      all_goals simp [x,y] at p ⊢; omega
    · intro p
      obtain ⟨zok,x,y,e,w⟩ := p
      simp [x,y] at zok ⊢ <;> omega

theorem exit_iff (b : State m A) : Exit t b ↔
    b.z = true ∧ imb b.X = 0 ∧ imb b.Y = 0 ∧ ell t b = t.T ∧ b.Y (t.second,true) = true := by
  have eq : Exit t b ↔ Row t b ∧ high t b ≤ Ue t :=
    ⟨fun p => ⟨(ordinary_iff h b).mp (exit_ordinary p),p.2.2⟩,
      fun p => ⟨((ordinary_iff h b).mpr p.1).1,((ordinary_iff h b).mpr p.1).2.1,p.2⟩⟩
  obtain ⟨d,e,k⟩ := minor h b
  rw [eq,Row,Ue,high,← bit_true (b.Y (t.second,true))]
  have lim := bit_range (b.Y (t.second,true))
  cases z : b.z <;> simp only [show bit true = 1 from rfl,show bit false = 0 from rfl,
      ite_true,Bool.false_eq_true,ite_false,Int.mul_zero,Int.mul_one]
  all_goals
    constructor
    · rintro ⟨(⟨x,y,r⟩ | ⟨x,y⟩),p⟩
      all_goals simp [x,y] at p ⊢; omega
    · intro p
      obtain ⟨zok,x,y,e,w⟩ := p
      simp [x,y] at zok ⊢ <;> omega

theorem disjoint {b : State m A} (a : Entry t b) (e : Exit t b) : False :=
  Bool.noConfusion (((entry_iff h b).mp a).1.symm.trans ((exit_iff h b).mp e).1)

end Bloom.Logic
