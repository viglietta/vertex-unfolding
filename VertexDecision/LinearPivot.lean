import VertexDecision.Twin

noncomputable section
namespace VertexDecision.Linear
open Finset
open scoped Classical

variable {I : Type} [Finite I]

theorem crossing (r : I → ℝ) (x : ℝ) (p : Nonempty I) :
    ∃ i j : I, ∃ t : ℝ, SmallRat 0 t ∧
      let y := (r i+r j)/2+t
      ∀ k, (x < r k → y < r k) ∧ (r k < x → r k < y) ∧ (x = r k → y = r k) := by
  let _ := Fintype.ofFinite I
  by_cases e : ∃ i, x = r i
  · obtain ⟨i,rfl⟩ := e
    refine ⟨i,i,0,SmallRat.zero _,?_⟩
    simp
  have ne (i) : x ≠ r i := fun h => e ⟨i,h⟩
  let l := univ.filter fun i => r i < x
  let u := univ.filter fun i => x < r i
  have ml (i) (h : r i < x) : i ∈ l := mem_filter.mpr ⟨mem_univ _,h⟩
  have mu (i) (h : x < r i) : i ∈ u := mem_filter.mpr ⟨mem_univ _,h⟩
  by_cases a : l.Nonempty
  · obtain ⟨i,hi,left⟩ := exists_max_image l r a
    have li : r i < x := (mem_filter.mp hi).2
    by_cases b : u.Nonempty
    · obtain ⟨j,hj,right⟩ := exists_min_image u r b
      have uj : x < r j := (mem_filter.mp hj).2
      refine ⟨i,j,0,SmallRat.zero _,?_⟩
      intro y k; dsimp [y]
      exact ⟨fun h => by linarith only [li,uj,right k (mu k h)],
        fun h => by linarith only [li,uj,left k (ml k h)],fun h => (ne k h).elim⟩
    refine ⟨i,i,1,SmallRat.one _,?_⟩
    intro y k; dsimp [y]
    exact ⟨fun h => (b ⟨k,mu k h⟩).elim,
      fun h => by linarith only [left k (ml k h)],fun h => (ne k h).elim⟩
  obtain ⟨k⟩ := p
  have b : u.Nonempty := ⟨k,mu k ((ne k).lt_or_gt.resolve_right fun h => a ⟨k,ml k h⟩)⟩
  obtain ⟨i,hi,right⟩ := exists_min_image u r b
  refine ⟨i,i,-1,(SmallRat.one _).neg,?_⟩
  intro y k; dsimp [y]
  exact ⟨fun h => by linarith only [right k (mu k h)],
    fun h => (a ⟨k,ml k h⟩).elim,fun h => (ne k h).elim⟩

def demand (strict : Bool) (x : ℝ) := if strict then 0 < x else 0 ≤ x

theorem preserve (strict : Bool) (a b x y : ℝ)
    (k : (x < -b/a → y < -b/a) ∧ (-b/a < x → -b/a < y) ∧ (x = -b/a → y = -b/a))
    (h : demand strict (a*x+b)) : demand strict (a*y+b) := by
  by_cases z : a = 0
  · simpa [z] using h
  have base : a*(-b/a)+b = 0 := by field_simp; ring
  rcases lt_trichotomy x (-b/a) with e|e|e
  · rcases lt_or_gt_of_ne z with l|l
    · have u := mul_lt_mul_of_neg_left (k.1 e) l
      cases strict <;> simp [demand] <;> linarith only [u,base]
    have u := mul_lt_mul_of_pos_left e l
    cases strict <;> simp [demand] at h <;> exfalso <;> linarith only [u,base,h]
  · rwa [k.2.2 e,← e]
  · rcases lt_or_gt_of_ne z with l|l
    · have u := mul_lt_mul_of_neg_left e l
      cases strict <;> simp [demand] at h <;> exfalso <;> linarith only [u,base,h]
    have u := mul_lt_mul_of_pos_left (k.2.1 e) l
    cases strict <;> simp [demand] <;> linarith only [u,base]

def pivot (a : I → ℝ) (i j : I) (t : ℝ) (b : I → ℝ) (k : I) :=
  a k*((-b i/a i + -b j/a j)/2 + t)+b k

theorem project (strict : I → Bool) (a b : I → ℝ) (p : Nonempty I) (x : ℝ)
    (h : ∀ k, demand (strict k) (a k*x+b k)) :
    ∃ i j : I, ∃ t, SmallRat 0 t ∧ ∀ k, demand (strict k) (pivot a i j t b k) := by
  obtain ⟨i,j,t,ht,w⟩ := crossing (fun k => -b k/a k) x p
  exact ⟨i,j,t,ht,fun k => preserve _ _ _ _ _ (w k) (h k)⟩

omit [Finite I] in
theorem expand (a : I → ℝ) (i j : I) (t : ℝ) (b c : I → ℝ) (k : I) (y : ℝ) :
    pivot a i j t (fun l => b l*y+c l) k =
      pivot a i j 0 b k*y+pivot a i j t c k := by
  unfold pivot
  simp only [div_eq_mul_inv]
  ring

omit [Finite I] in
theorem paired {s : Seeds} {n : ℕ} {a b a' b' : I → ℝ}
    (ha : ∀ i, Twin s n (a i) (a' i)) (hb : ∀ i, Twin s n (b i) (b' i))
    (i j : I) {t : ℝ} (ht : SmallRat 0 t) (k : I) :
    Twin s (6*n+4) (pivot a i j t b k) (pivot a' i j t b' k) := by
  exact (((ha k).mul (((((hb i).neg.div (ha i)).add ((hb j).neg.div (ha j))).div
    Twin.two).add (Twin.fixed ht))).add (hb k)).mono (by omega)

end VertexDecision.Linear
