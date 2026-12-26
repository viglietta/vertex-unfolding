import VertexDecision.WeakPrecision

noncomputable section
namespace VertexDecision.Narrow
open Flare Branches
open WeakPrecision (cos_le)

def Small (a : Turn) : Prop := 999/1000 ≤ a.c ∧ 0 ≤ a.s ∧ a.s ≤ 27/1000

def tip (a b : Turn) : V2 :=
  b.act ((2*a.c - 2/25*a.s, -(2*a.s) - 2/25*a.c) - ((3,-3/500) : V2))

def height (p : V2) : ℝ := p.1 - p.2/25 + 24926/25000

theorem identity (a b : Turn) :
    height (tip a b) =
      1252/625 * (a.c*b.c + a.s*b.s - 1) +
      75006/25000 * (1-b.c) + 57/500*b.s := by
  simp only [height, tip, Turn.act, Prod.fst_sub, Prod.snd_sub]
  ring

theorem loss {a : Turn} (ha : Small a) :
    a.s^2 ≤ 2*(1-a.c) ∧ 1999/1000*(1-a.c) ≤ a.s^2 := by
  constructor
  · nlinarith only [a.unit,sq_nonneg (1-a.c)]
  · nlinarith only [a.unit,mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr (cos_le a))]

theorem step {a b : Turn} (ha : Small a) (hb : Small b)
    (test : height (tip a b) ≤ 0) : b.s ≤ 9*a.s^2 := by
  rw [identity] at test
  nlinarith only [test, (loss ha).2, cos_le b,
    mul_nonneg (sub_nonneg.mpr (cos_le a)) (sub_nonneg.mpr (cos_le b)),
    mul_nonneg ha.2.1 hb.2.1]

theorem strict_step {a b : Turn} (ha : Small a) (hb : Small b)
    (bp : 0 < b.s) (cut : 4*b.s ≤ a.s^2) : height (tip a b) < 0 := by
  rw [identity]
  have h : 1-b.c ≤ b.s := by
    nlinarith only [(loss hb).2,bp,mul_le_mul_of_nonneg_right hb.2.2 bp.le]
  nlinarith only [h, (loss ha).1, cut, bp,
    mul_le_mul_of_nonneg_right ha.2.2 bp.le,
    mul_le_mul_of_nonneg_left (cos_le b) (show 0 ≤ a.c by linarith only [ha.1])]

def Row (a : ℕ → Turn) (n : ℕ) : Prop :=
  (∀ i, i ≤ n → Small (a i)) ∧
  ∀ i, i < n → height (tip (a i) (a (i+1))) ≤ 0

theorem row_bound {a : ℕ → Turn} {n : ℕ} (r : Row a n) :
    9 * (a n).s < (1/2 : ℝ) ^ (2 ^ (n+1) : ℕ) := by
  induction n with
  | zero =>
    norm_num
    linarith only [(r.1 0 le_rfl).2.2]
  | succ i ih =>
    have sub : Row a i :=
      ⟨fun k hk => r.1 k (by omega), fun k hk => r.2 k (by omega)⟩
    have s := step (sub.1 i le_rfl) (r.1 (i+1) le_rfl) (r.2 i (by omega))
    have nn : 0 ≤ 9*(a i).s := by linarith only [(sub.1 i le_rfl).2.1]
    rw [pow_succ 2 (i+1),pow_mul]
    nlinarith only [s, pow_lt_pow_left₀ (ih sub) nn (show (2:ℕ) ≠ 0 by decide)]

def spin (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 27/1000) : Turn where
  c := Real.sqrt (1-x^2)
  s := x
  unit := by
    have p : 0 ≤ 1-x^2 := by nlinarith only [lo,hi]
    rw [Real.sq_sqrt p]
    ring

theorem positive_schedule {ε : ℝ} (pos : 0 < ε) :
    ∃ a : ℕ → Turn, (∀ i, Small (a i) ∧ 0 < (a i).s ∧ (a i).s < ε) ∧
      ∀ i, 4 * (a (i+1)).s ≤ (a i).s ^ 2 := by
  let s : ℕ → ℝ := Nat.rec (min (ε/2) (27/1000)) (fun _ v => v^2/4)
  have h (i : ℕ) : 0 < s i ∧ s i ≤ 27/1000 ∧ s i < ε := by
    induction i with
    | zero =>
      change 0 < min (ε/2) (27/1000) ∧ _ ∧ min (ε/2) (27/1000) < ε
      exact ⟨lt_min (by positivity) (by norm_num),min_le_right _ _,
        lt_of_le_of_lt (min_le_left _ _) (by linarith only [pos])⟩
    | succ i ih =>
      change 0 < s i ^ 2 / 4 ∧ s i ^ 2 / 4 ≤ 27/1000 ∧ s i ^ 2 / 4 < ε
      have lt : s i ^ 2 / 4 < s i := by nlinarith [ih.1,ih.2.1]
      exact ⟨by have := ih.1; positivity, lt.le.trans ih.2.1, lt.trans ih.2.2⟩
  let a : ℕ → Turn := fun i => spin (s i) (h i).1.le (h i).2.1
  have small (i : ℕ) : Small (a i) := by
    refine ⟨?_,(h i).1.le,(h i).2.1⟩
    have cp : 0 ≤ (a i).c := Real.sqrt_nonneg _
    have hi : (a i).s ≤ 27/1000 := (h i).2.1
    have lo : 0 < (a i).s := (h i).1
    nlinarith only [cp,hi,lo,(a i).unit]
  refine ⟨a,fun i => ⟨small i,(h i).1,(h i).2.2⟩,fun i => ?_⟩
  change 4 * (s i ^ 2 / 4) ≤ s i ^ 2
  linarith

theorem positive_rows {ε : ℝ} (pos : 0 < ε) :
    ∃ a : ℕ → Turn, (∀ i, Small (a i) ∧ 0 < (a i).s ∧ (a i).s < ε) ∧
      ∀ i, height (tip (a i) (a (i+1))) < 0 := by
  obtain ⟨a,w,q⟩ := positive_schedule pos
  exact ⟨a,w,fun i => strict_step (w i).1 (w (i+1)).1 (w (i+1)).2.1 (q i)⟩

end VertexDecision.Narrow
