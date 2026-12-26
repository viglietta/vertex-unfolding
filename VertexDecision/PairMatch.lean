import VertexDecision.PairTerms

noncomputable section
namespace VertexDecision.Sampling
open Finset
open scoped Classical

def Smaller (N : ℕ) (f g : Mon → ℝ) (i j : Mon) :=
  f i * 2^(N+1) ≤ f j ∧ g i * 2^(N+1) ≤ g j

structure Matched (N : ℕ) (f g : Mon → ℝ) : Prop where
  left : Weights f
  right : Weights g
  order : ∀ i j, deg i ≤ N → deg j ≤ N → i ≠ j →
    Smaller N f g i j ∨ Smaller N f g j i

variable {N n : ℕ} {f g : Mon → ℝ}

private theorem lead (t : Finset Mon) (a : Mon → ℤ) (j : Mon)
    (mass : ∑ i ∈ t, |a i| ≤ 2^N) (ok : j ∈ t) (ne : a j ≠ 0)
    (hf : Weights f)
    (first : ∀ i ∈ t, i ≠ j → f i * 2^(N+1) ≤ f j) :
    (0 < ∑ i ∈ t, (a i:ℝ)*f i) ↔ 0 < a j := by
  have err : |∑ i ∈ t.erase j, (a i:ℝ)*f i| * 2^(N+1) ≤ (2:ℝ)^N * f j := by
    have z : ∑ i ∈ t.erase j, |(a i:ℝ)| ≤ (2:ℝ)^N := by
      have z := (sum_le_sum_of_subset_of_nonneg (erase_subset j t)
        (fun i _ _ => abs_nonneg (a i))).trans mass
      exact_mod_cast z
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right z (hf.pos j).le)
    rw [sum_mul,sum_mul]
    apply sum_le_sum
    intro i hi
    have w := mem_erase.mp hi
    rw [abs_mul,abs_of_pos (hf.pos i),mul_assoc]
    exact mul_le_mul_of_nonneg_left (first i w.2 w.1) (abs_nonneg _)
  have p := hf.pos j
  have q := pow_pos (show (0:ℝ) < 2 by norm_num) N
  have b : |∑ i ∈ t.erase j, (a i:ℝ)*f i| < f j := by
    apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 2^(N+1))
    exact err.trans_lt (by rw [pow_succ]; nlinarith only [mul_pos q p])
  obtain ⟨lo,hi⟩ := abs_lt.mp b
  rw [← add_sum_erase _ _ ok]
  constructor
  · intro hp
    by_contra bad
    have h : (a j:ℝ) ≤ -1 := by exact_mod_cast (show a j ≤ -1 by omega)
    linarith only [hp,hi,mul_le_mul_of_nonneg_right h p.le]
  · intro h
    have z : (1:ℝ) ≤ a j := by exact_mod_cast (show 1 ≤ a j by omega)
    linarith only [lo,mul_le_mul_of_nonneg_right z p.le]

theorem Matched.grouped (s : Matched N f g) (t : Finset Mon) (a : Mon → ℤ)
    (small : ∀ i ∈ t, deg i ≤ N) (mass : ∑ i ∈ t, |a i| ≤ 2^N) :
    (0 < ∑ i ∈ t, (a i:ℝ)*f i) ↔ 0 < ∑ i ∈ t, (a i:ℝ)*g i := by
  let u := t.filter fun i => a i ≠ 0
  have reduce (v : Mon → ℝ) : ∑ i ∈ u, (a i:ℝ)*v i = ∑ i ∈ t, (a i:ℝ)*v i := by
    apply sum_subset (filter_subset _ _)
    intro i hi out
    have z : a i = 0 := by by_contra h; exact out (mem_filter.mpr ⟨hi,h⟩)
    simp [z]
  rw [← reduce,← reduce]
  by_cases p : u.Nonempty
  · obtain ⟨j,hj,top⟩ := exists_max_image u f p
    have d (i) (hi : i ∈ u) := small i (mem_filter.mp hi).1
    have first (i) (hi : i ∈ u) (e : i ≠ j) : Smaller N f g i j := by
      rcases s.order i j (d i hi) (d j hj) e with yes|no
      · exact yes
      have z : (1:ℝ) < 2^(N+1) := one_lt_pow₀ (by norm_num) (by omega)
      exact ((not_lt_of_ge (no.1.trans (top i hi))) (lt_mul_of_one_lt_right (s.left.pos j) z)).elim
    have w := (sum_le_sum_of_subset_of_nonneg (show u ⊆ t from filter_subset _ _)
      (fun i _ _ => abs_nonneg (a i))).trans mass
    have ne : a j ≠ 0 := (mem_filter.mp hj).2
    exact (lead u a j w hj ne s.left (fun i h e => (first i h e).1)).trans
      (lead u a j w hj ne s.right (fun i h e => (first i h e).2)).symm
  · simp [not_nonempty_iff_eq_empty.mp p]

theorem Matched.sign (s : Matched N f g) {x y : ℝ} (a : Terms f g n x y) (b : n ≤ N) :
    (0 < x ↔ 0 < y) := by
  obtain ⟨I,t,c,e,h,k,rfl,rfl⟩ := a.mono b
  let u := t.image e
  let w (j) := ∑ i ∈ t with e i = j, c i
  have sub (i : I) (hi : i ∈ t) : e i ∈ u := mem_image_of_mem _ hi
  have group (v : Mon → ℝ) :
      ∑ j ∈ u, (w j:ℝ)*v j = ∑ i ∈ t, (c i:ℝ)*v (e i) := by
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to sub (fun i => (c i:ℝ)*v (e i)))
    apply sum_congr rfl
    intro j _
    unfold w
    rw [Int.cast_sum,sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [← group,← group]
  apply s.grouped
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact h i hi
  · refine le_trans ?_ k
    rw [← sum_fiberwise_of_maps_to sub (fun i => |c i|)]
    exact sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _

end VertexDecision.Sampling
