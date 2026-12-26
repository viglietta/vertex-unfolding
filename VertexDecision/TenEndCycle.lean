import VertexDecision.TenEnd

noncomputable section
namespace VertexDecision.Ten.End
open Flare

variable {n m : ℕ} [NeZero n] [NeZero m] {f : Fin n → V2} {h τ : ℝ}

def frac (τ : ℝ) : Fin 7 → ℝ
  | 0 => 0
  | 1 => τ
  | 2 => 1/3
  | 3 => 1/2
  | 4 => 2/3
  | 5 => 1-τ
  | 6 => 1

theorem increasing (p : 0 < τ) (s : τ ≤ 1/100) : StrictMono (frac τ) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> norm_num [frac,Fin.reduceFinMk] <;> linarith

abbrev Index (n : ℕ) := Fin n × Fin 7

def finish (a b : Index n) : Fin 7 := if a.1=b.1 then b.2 else 6

def expand (f : Fin n → V2) (h τ : ℝ) (c : Fin m → Index n) (i : Fin m) :=
  bend h (f (c i).1) (f ((c i).1+1)) (frac τ (c i).2)

abbrev Laws (c : Fin m → Index n) :=
  (∀ i : Fin n, i ≠ i+2 ∧ i+1 ≠ i+2) ∧
  (∀ i : Fin m, i ≠ i+2 ∧ i+1 ≠ i+2) ∧
  (∀ i, (c i).2 < finish (c i) (c (i+1)) ∧
    ((c i).1 = (c (i+1)).1 ∨ ((c (i+1)).1 = (c i).1+1 ∧ (c (i+1)).2=0))) ∧
  (∀ i j, i ≠ j → i+1 ≠ j →
    let a := c i
    let b := finish a (c (i+1))
    let x := c j
    if a.1=x.1 then x.2 < a.2 ∨ b < x.2
    else if x.2=0 then a.1+1 ≠ x.1 ∨ b < 6
    else (a.1 ≠ x.1 ∧ a.1+1 ≠ x.1) ∨ (a.1 ≠ x.1+1 ∧ a.1+1 ≠ x.1+1))

theorem Base.side (H : Base h f) {i : Fin n} (ne : i ≠ i+2 ∧ i+1 ≠ i+2) :
    0 < sq2 (f (i+1)-f i) := by
  let w := f (i+1)-f i
  change 0 < w.1*w.1+w.2*w.2
  by_contra! bad
  have a : w.1=0 := by nlinarith only [bad,sq_nonneg w.1,sq_nonneg w.2]
  have b : w.2=0 := by nlinarith only [bad,sq_nonneg w.1,sq_nonneg w.2]
  have z := H.support i (i+2) ne.1 ne.2
  change 500*h < Plane.det w _ at z
  simp only [Plane.det,a,b,zero_mul,sub_zero] at z
  linarith only [z,H.pos]

def CCW (g : Fin m → V2) := ∀ i j, i ≠ j → i+1 ≠ j →
  0 < Plane.det (g (i+1)-g i) (g j-g i)

theorem Base.ccw (H : Base h f) (p : 0 < τ) (s : τ ≤ 1/100)
    {c : Fin m → Index n} (check : Laws c) : CCW (expand f h τ c) := by
  intro i j a b
  have mono := increasing p s
  have low (k : Fin 7) : 0 ≤ frac τ k := mono.monotone (Fin.zero_le k)
  have high (k : Fin 7) : frac τ k ≤ 1 :=
    show frac τ k ≤ frac τ 6 from mono.monotone (Fin.le_last k)
  have height (k : Fin m) : frac τ (c k).2 < 1 :=
    lt_of_lt_of_le (mono (check.2.2.1 k).1) (high _)
  have edge : expand f h τ c (i+1) =
      bend h (f (c i).1) (f ((c i).1+1)) (frac τ (finish (c i) (c (i+1)))) := by
    unfold expand finish
    rcases (check.2.2.1 i).2 with eq|⟨eq,z⟩
    · rw [ite_eq_left eq,eq]
    split
    · next e => rw [e]
    rw [eq,z]
    exact (at_zero h _ _).trans (at_one h _ _).symm
  rw [edge]
  unfold expand
  rw [along]
  have q := mono (check.2.2.1 i).1
  refine mul_pos (sub_pos.mpr q) ?_
  have d := check.2.2.2 i j a b
  dsimp only at d
  split at d
  · next eq =>
      rw [← eq,local_det]
      refine mul_pos (mul_pos H.pos ?_) (H.side (check.1 _))
      rcases d with l|r
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr (mono l)) (sub_neg.mpr ((mono l).trans q))
      exact mul_pos (sub_pos.mpr (q.trans (mono r))) (sub_pos.mpr (mono r))
  next ne =>
    split at d
    · next eq =>
        rw [eq]
        rw [show frac τ 0 = 0 from rfl,at_zero]
        by_cases k : (c i).1+1 = (c j).1
        · rw [← k]
          have z := local_det h (frac τ (c i).2)
            (frac τ (finish (c i) (c (i+1)))) 1 (f (c i).1) (f ((c i).1+1))
          rw [at_one] at z
          rw [z]
          exact mul_pos (mul_pos H.pos (mul_pos (sub_pos.mpr (height i))
            (sub_pos.mpr (mono (d.resolve_left (not_not.mpr k)))))) (H.side (check.1 _))
        exact lt_trans (by linarith only [H.pos]) (H.far (low _) q.le (high _) ne k)
    next nz =>
      have hr : 0 < frac τ (c j).2 :=
        mono (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm nz))
      exact H.other (low _) q.le (high _) hr (height j) d

theorem CCW.distinct {g : Fin m → V2} (c : CCW g)
    (room : ∀ i : Fin m, i ≠ i+2 ∧ i+1 ≠ i+2) : Function.Injective g := by
  intro i j eq
  by_contra ne
  by_cases a : i+1 = j
  · have z := c i (i+2) (room i).1 (room i).2
    rw [a,eq,sub_self] at z
    norm_num [Plane.det] at z
  have z := c i j ne a
  rw [eq,sub_self] at z
  norm_num [Plane.det] at z

structure Strict (g : Fin m → V2) : Prop where
  turns : CCW g
  size : (Set.range g).ncard = m
  small : m ≤ 10

theorem Base.strict (H : Base h f) (p : 0 < τ) (s : τ ≤ 1/100)
    {c : Fin m → Index n} (check : Laws c) (sm : m ≤ 10) :
    Strict (expand f h τ c) := by
  have z := H.ccw p s check
  refine ⟨z,?_,sm⟩
  rw [Set.ncard_range_of_injective (z.distinct check.2.1)]
  simp

end VertexDecision.Ten.End
