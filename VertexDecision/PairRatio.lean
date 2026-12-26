import VertexDecision.PairMatch

noncomputable section
namespace VertexDecision.Sampling
open scoped Classical

def Ratio (f g : Mon → ℝ) (n : ℕ) (x y : ℝ) :=
  ∃ a b c d, Terms f g n a b ∧ Terms f g n c d ∧ c ≠ 0 ∧ d ≠ 0 ∧
    x = a/c ∧ y = b/d

variable {N n m : ℕ} {f g : Mon → ℝ} {x y u v : ℝ}

namespace Ratio

theorem mono (a : Ratio f g n x y) (le : n ≤ m) : Ratio f g m x y := by
  obtain ⟨a,b,c,d,p,q,k⟩ := a
  exact ⟨a,b,c,d,p.mono le,q.mono le,k⟩

theorem neg (a : Ratio f g n x y) : Ratio f g n (-x) (-y) := by
  obtain ⟨a,b,c,d,p,q,k,l,rfl,rfl⟩ := a
  exact ⟨-a,-b,c,d,p.neg,q,k,l,(neg_div ..).symm,(neg_div ..).symm⟩

variable (s : Matched N f g)
include s

theorem pos (t : Ratio f g n x y) (le : n ≤ N) : 0 < x ↔ 0 < y := by
  obtain ⟨a,b,c,d,p,q,_,_,rfl,rfl⟩ := t
  have h : a < 0 ↔ b < 0 := by simpa using s.sign p.neg le
  have k : c < 0 ↔ d < 0 := by simpa using s.sign q.neg le
  rw [div_pos_iff,div_pos_iff,s.sign p le,s.sign q le,h,k]

theorem constant (t : SmallRat n x) : Ratio f g n x x := by
  obtain ⟨a,b,k,p,q,rfl⟩ := t
  have hb : (b:ℝ) ≠ 0 := by exact_mod_cast k
  exact ⟨a,a,b,b,Terms.integer s.left s.right _ p,Terms.integer s.left s.right _ q,hb,hb,rfl,rfl⟩

theorem inv (t : Ratio f g n x y) (le : n ≤ N) : Ratio f g n x⁻¹ y⁻¹ := by
  obtain ⟨a,b,c,d,p,q,_,_,rfl,rfl⟩ := t
  have h : a < 0 ↔ b < 0 := by simpa using s.sign p.neg le
  have k : a = 0 ↔ b = 0 := by
    rw [le_antisymm_iff,le_antisymm_iff,← not_lt,← not_lt,← not_lt,← not_lt,s.sign p le,h]
  by_cases e : a = 0
  · simpa [e,k.mp e] using constant s (SmallRat.zero n)
  exact ⟨c,d,a,b,q,p,e,mt k.mpr e,by simp,by simp⟩

theorem absolute (t : Ratio f g n x y) (le : n ≤ N) : Ratio f g n |x| |y| := by
  rcases lt_or_ge 0 x with h|h
  · rw [abs_of_pos h,abs_of_pos ((pos s t le).mp h)]
    exact t
  have k := le_of_not_gt (mt (pos s t le).mpr (not_lt_of_ge h))
  rw [abs_of_nonpos h,abs_of_nonpos k]
  exact t.neg

theorem mul (t : Ratio f g n x y) (w : Ratio f g m u v) :
    Ratio f g (n+m) (x*u) (y*v) := by
  obtain ⟨a,b,c,d,p,q,k,l,rfl,rfl⟩ := t
  obtain ⟨e,i,j,r,o,h,mj,mr,rfl,rfl⟩ := w
  exact ⟨a*e,b*i,c*j,d*r,p.mul o s.left s.right,q.mul h s.left s.right,
    mul_ne_zero k mj,mul_ne_zero l mr,div_mul_div_comm ..,div_mul_div_comm ..⟩

end Ratio

end VertexDecision.Sampling
