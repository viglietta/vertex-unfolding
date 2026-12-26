import VertexDecision.PairRatio

noncomputable section
namespace VertexDecision.Sampling
open Finset
open scoped Classical
variable {n m N : ℕ} {x y u v : ℝ} {f g : Mon → ℝ}

theorem Terms.merge (c : Terms f g n x y) (d : Terms f g n u v) :
    Terms f g (n+1) (x+u) (y+v) := by
  obtain ⟨I,t,a,i,h,k,rfl,rfl⟩ := c
  obtain ⟨J,s,b,j,l,w,rfl,rfl⟩ := d
  refine ⟨I ⊕ J,t.disjSum s,Sum.elim a b,Sum.elim i j,?_,?_,?_,?_⟩
  · intro z hz
    rcases mem_disjSum.mp hz with ⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
    · exact (h _ hp).trans (by omega)
    · exact (l _ hp).trans (by omega)
  · rw [sum_disjSum,pow_succ,mul_two]
    exact add_le_add k w
  · rw [sum_disjSum]; rfl
  · rw [sum_disjSum]; rfl


theorem Ratio.add (s : Matched N f g) (t : Ratio f g n x y) (w : Ratio f g m u v) :
    Ratio f g (n+m+1) (x+u) (y+v) := by
  obtain ⟨a,b,c,d,p,q,k,l,rfl,rfl⟩ := t
  obtain ⟨e,i,j,r,o,h,mj,mr,rfl,rfl⟩ := w
  exact ⟨a*j+c*e,b*r+d*i,c*j,d*r,(p.mul h s.left s.right).merge (q.mul o s.left s.right),
    (q.mul h s.left s.right).mono (by omega),mul_ne_zero k mj,mul_ne_zero l mr,
    by field_simp,by field_simp⟩

theorem Matched.agrees (a : Matched N f g) (s : Seeds)
    (v : ∀ x y, s x y → ∃ i, deg i ≤ 1 ∧ x = f i ∧ y = g i) : Agrees s N := by
  have good {k x y} (h : Twin s k x y) (e : k ≤ N) : Ratio f g k x y := by
    induction h with
    | @var x y h =>
      obtain ⟨i,t,rfl,rfl⟩ := v x y h
      have z : Terms f g 1 (f i) (g i) := by
        simpa using Terms.single (f:=f) (g:=g) i 1 t (by decide)
      have o : Terms f g 1 1 1 := by
        simpa using Terms.integer a.left a.right 1 (n:=1) (by decide)
      exact ⟨_,_,_,_,z,o,one_ne_zero,one_ne_zero,(div_one _).symm,(div_one _).symm⟩
    | fixed h => exact Ratio.constant a h
    | mono _ hl ih => exact (ih (hl.trans e)).mono hl
    | add _ _ ih jh => exact Ratio.add a (ih (by omega)) (jh (by omega))
    | mul _ _ ih jh => exact Ratio.mul a (ih (by omega)) (jh (by omega))
    | neg _ ih => exact (ih e).neg
    | abs _ ih => exact Ratio.absolute a (ih e) e
    | inv _ ih => exact Ratio.inv a (ih e) e
  exact fun _ _ _ h e => Ratio.pos a (good h e) e

end VertexDecision.Sampling
