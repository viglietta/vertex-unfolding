import VertexDecision.Twin

noncomputable section
namespace VertexDecision.Sampling
open Finset
open scoped Classical

abbrev Mon := ℕ × ℕ × ℕ × ℕ × ℕ

def deg (i : Mon) := i.1+i.2.1+i.2.2.1+i.2.2.2.1+i.2.2.2.2

def Terms (f g : Mon → ℝ) (n : ℕ) (x y : ℝ) :=
  ∃ (I : Type) (t : Finset I) (a : I → ℤ) (e : I → Mon),
    (∀ i ∈ t, deg (e i) ≤ n) ∧ (∑ i ∈ t, |a i|) ≤ (2:ℤ)^n ∧
    x = ∑ i ∈ t, (a i : ℝ) * f (e i) ∧ y = ∑ i ∈ t, (a i : ℝ) * g (e i)

structure Weights (f : Mon → ℝ) : Prop where
  unit : f 0 = 1
  add : ∀ i j, f (i+j) = f i*f j
  pos : ∀ i, 0 < f i

namespace Terms

variable {f g : Mon → ℝ} {m n : ℕ} {x y u v : ℝ}

theorem mono (a : Terms f g n x y) (e : n ≤ m) : Terms f g m x y := by
  obtain ⟨I,t,b,i,h,k,r,s⟩ := a
  exact ⟨I,t,b,i,fun j m => (h j m).trans e,k.trans (pow_le_pow_right₀ (by decide) e),r,s⟩

theorem single (i : Mon) (a : ℤ) (h : deg i ≤ n) (k : |a| ≤ 2^n) :
    Terms f g n (a * f i) (a * g i) := by
  refine ⟨Unit,{()},fun _ => a,fun _ => i,fun _ _ => h,by simpa using k,by simp,by simp⟩

theorem integer (hf : Weights f) (hg : Weights g) (a : ℤ) (k : |a| ≤ 2^n) :
    Terms f g n a a := by
  simpa [hf.unit,hg.unit] using single (f:=f) (g:=g) 0 a (show deg 0 ≤ n from Nat.zero_le _) k

theorem neg (c : Terms f g n x y) : Terms f g n (-x) (-y) := by
  obtain ⟨I,t,a,i,h,k,rfl,rfl⟩ := c
  refine ⟨I,t,fun j => -a j,i,h,by simpa using k,?_,?_⟩ <;> simp [sum_neg_distrib]

theorem add (c : Terms f g n x y) (d : Terms f g m u v) :
    Terms f g (n+m+1) (x+u) (y+v) := by
  obtain ⟨I,t,a,i,h,k,rfl,rfl⟩ := c
  obtain ⟨J,s,b,j,l,w,rfl,rfl⟩ := d
  refine ⟨I ⊕ J,t.disjSum s,Sum.elim a b,Sum.elim i j,?_,?_,?_,?_⟩
  · intro z hz
    rcases mem_disjSum.mp hz with ⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
    · exact (h _ hp).trans (by omega)
    · exact (l _ hp).trans (by omega)
  · rw [sum_disjSum,pow_succ,mul_two]
    exact add_le_add (k.trans (pow_le_pow_right₀ (by decide) (by omega)))
      (w.trans (pow_le_pow_right₀ (by decide) (by omega)))
  · rw [sum_disjSum]; rfl
  · rw [sum_disjSum]; rfl

theorem mul (c : Terms f g n x y) (d : Terms f g m u v) (hf : Weights f) (hg : Weights g) :
    Terms f g (n+m) (x*u) (y*v) := by
  obtain ⟨I,t,a,i,h,k,rfl,rfl⟩ := c
  obtain ⟨J,s,b,j,l,w,rfl,rfl⟩ := d
  refine ⟨I × J,t ×ˢ s,fun z => a z.1*b z.2,fun z => i z.1+j z.2,?_,?_,?_,?_⟩
  · rintro ⟨p,q⟩ hz
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    have e := add_le_add (h p hp) (l q hq)
    simp only [deg,Prod.fst_add,Prod.snd_add] at e ⊢
    omega
  · rw [sum_product,pow_add]
    simp only [abs_mul,← mul_sum,← sum_mul]
    exact mul_le_mul k w (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  all_goals
    rw [sum_product,sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    simp only [Int.cast_mul,hf.add,hg.add]
    ring

end Terms
end VertexDecision.Sampling
