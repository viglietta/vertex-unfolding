module

public import ConvexUnfolding.Nets.Guards.GuardFormula

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Rim forests of the template satisfy the structural clauses (Lemma H1.1, combinatorial part)

A *rim forest* of the 71-vertex template (`IsRimForest par`) assigns to every helper `z`
(`3 ≤ z < 71`) a parent `par z` among its template neighbours, such that some height function
decreases along parent edges (so iterating `par` from a helper reaches a corner `0, 1, 2`).
This is the cut forest of Lemma H1.1 of
the design notes, §6.1 (and
`IsRimForest` of the Dürer formalisation); that the cut edges of a spanning tree of the dual graph
of the 137 faces form such a forest (Lemma H2.1 there) is **not** proved here.

Its truth assignment `forestAsg par` on names (see `ConvexUnfolding.Nets.Guards.GuardFormula`): `P_z_w` iff
`par z = w`; `D_z_x` iff `x` is a proper helper ancestor of `z` (`Anc par x z`); `R_z_r` iff the
corner reached from `z` is `r` (`Root par r z`); `A_s_z` iff `z ≠ 3` descends from `3` through a
child of `3` that is in `ARC` (`s = 1`) or not (`s = 2`) (`Sec par s z`); `PS` iff `par 3 ∈ ARC`.

Proved here:
* `forest_struct_sat`: for a rim forest, `forestAsg par` satisfies every clause of `genStruct`
  (the 52,274 structural clauses produced by the generator);
* `edgeClause_false_iff`, `hubClause_false_iff`: the meaning of a falsified geometric clause
  (Lemma H1.2, combinatorial half): an edge tag `(x, y, I, O)` is falsified iff `par x = y`, every
  `z ∈ I∖{x}` has `x` as a proper ancestor and no `z ∈ O∖{x}` has; a hub tag `(s, I, O)` is
  falsified iff `PS` has the polarity of sector `s` and `I∖{3} ⊆ Z_s`, `(O∖{3}) ∩ Z_s = ∅`.
Nothing geometric (curvatures, margins, overlaps) is stated here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.Fib.Rup

/-- Helper vertex of the template. -/
def IsHelper (z : Nat) : Prop := 3 ≤ z ∧ z < 71

/-- A rim forest of the template. -/
def IsRimForest (par : Nat → Nat) : Prop :=
  (∀ z, IsHelper z → par z ∈ adj z) ∧ ∃ ht : Nat → Nat, ∀ z, IsHelper z → ht (par z) < ht z

/-- `x` is a proper helper ancestor of `z`. -/
inductive Anc (par : Nat → Nat) : Nat → Nat → Prop
  | step {z : Nat} : IsHelper z → IsHelper (par z) → Anc par (par z) z
  | up {x z : Nat} : IsHelper z → Anc par x (par z) → Anc par x z

/-- The corner reached from the helper `z` is `r`. -/
inductive Root (par : Nat → Nat) (r : Nat) : Nat → Prop
  | base {z : Nat} : IsHelper z → par z = r → r < 3 → Root par r z
  | up {z : Nat} : IsHelper z → IsHelper (par z) → Root par r (par z) → Root par r z

/-- `z ≠ 3` descends from `3` through a child `c` of `3` with `arcB c = (s == 1)`. -/
inductive Sec (par : Nat → Nat) (s : Nat) : Nat → Prop
  | base {z : Nat} : IsHelper z → z ≠ 3 → par z = 3 → arcB z = (s == 1) → Sec par s z
  | up {z : Nat} : IsHelper z → z ≠ 3 → IsHelper (par z) → par z ≠ 3 → Sec par s (par z) → Sec par s z

open Classical in
/-- The truth assignment of a parent function, on names. -/
noncomputable def forestAsg (par : Nat → Nat) (n : Nat) : Bool :=
  if n = 65536 then arcB (par 3)
  else if n / 16384 = 0 then decide (par (n % 16384 / 128) = n % 16384 % 128)
  else if n / 16384 = 1 then decide (Anc par (n % 16384 % 128) (n % 16384 / 128))
  else if n / 16384 = 2 then decide (Root par (n % 16384 % 128) (n % 16384 / 128))
  else if n / 16384 = 3 then decide (Sec par (n % 16384 / 128) (n % 16384 % 128))
  else false

/-! ## Literal and name lemmas -/

theorem litTrue_lp (b : Nat → Bool) (n : Nat) : litTrue b (lp n) = b n := by
  unfold litTrue lp
  have h1 : 2 * n / 2 = n := by omega
  have h2 : 2 * n % 2 = 0 := by omega
  rw [h1, h2]; cases b n <;> rfl

theorem litTrue_ln (b : Nat → Bool) (n : Nat) : litTrue b (ln n) = !b n := by
  unfold litTrue ln
  have h1 : (2 * n + 1) / 2 = n := by omega
  have h2 : (2 * n + 1) % 2 = 1 := by omega
  rw [h1, h2]; cases b n <;> rfl

theorem asg_P (par : Nat → Nat) {z w : Nat} (hz : z < 71) (hw : w < 128) :
    forestAsg par (nP z w) = true ↔ par z = w := by
  unfold forestAsg nP
  have h0 : 128 * z + w ≠ 65536 := by omega
  have h1 : (128 * z + w) / 16384 = 0 := by omega
  have h2 : (128 * z + w) % 16384 / 128 = z := by omega
  have h3 : (128 * z + w) % 16384 % 128 = w := by omega
  simp (config := { decide := true }) only [h0, h1, h2, h3, ↓reduceIte, decide_eq_true_eq]

theorem asg_D (par : Nat → Nat) {z x : Nat} (hz : z < 71) (hx : x < 128) :
    forestAsg par (nD z x) = true ↔ Anc par x z := by
  unfold forestAsg nD
  have h0 : 16384 + 128 * z + x ≠ 65536 := by omega
  have h1 : (16384 + 128 * z + x) / 16384 = 1 := by omega
  have h2 : (16384 + 128 * z + x) % 16384 / 128 = z := by omega
  have h3 : (16384 + 128 * z + x) % 16384 % 128 = x := by omega
  simp (config := { decide := true }) only [h0, h1, h2, h3, ↓reduceIte, decide_eq_true_eq]

theorem asg_R (par : Nat → Nat) {z r : Nat} (hz : z < 71) (hr : r < 128) :
    forestAsg par (nR z r) = true ↔ Root par r z := by
  unfold forestAsg nR
  have h0 : 32768 + 128 * z + r ≠ 65536 := by omega
  have h1 : (32768 + 128 * z + r) / 16384 = 2 := by omega
  have h2 : (32768 + 128 * z + r) % 16384 / 128 = z := by omega
  have h3 : (32768 + 128 * z + r) % 16384 % 128 = r := by omega
  simp (config := { decide := true }) only [h0, h1, h2, h3, ↓reduceIte, decide_eq_true_eq]

theorem asg_A (par : Nat → Nat) {s z : Nat} (hs : s < 3) (hz : z < 128) :
    forestAsg par (nA s z) = true ↔ Sec par s z := by
  unfold forestAsg nA
  have h0 : 49152 + 128 * s + z ≠ 65536 := by omega
  have h1 : (49152 + 128 * s + z) / 16384 = 3 := by omega
  have h2 : (49152 + 128 * s + z) % 16384 / 128 = s := by omega
  have h3 : (49152 + 128 * s + z) % 16384 % 128 = z := by omega
  simp (config := { decide := true }) only [h0, h1, h2, h3, ↓reduceIte, decide_eq_true_eq]

theorem asg_PS (par : Nat → Nat) : forestAsg par nPS = arcB (par 3) := by
  unfold forestAsg nPS; simp

/-! ## The forest relations -/

section
variable {par : Nat → Nat}

theorem anc_helper : ∀ {x z : Nat}, Anc par x z → IsHelper x ∧ IsHelper z
  | _, _, Anc.step hz hp => ⟨hp, hz⟩
  | _, _, Anc.up hz h => ⟨(anc_helper h).1, hz⟩

theorem anc_ht {ht : Nat → Nat} (hht : ∀ z, IsHelper z → ht (par z) < ht z) :
    ∀ {x z : Nat}, Anc par x z → ht x < ht z
  | _, _, Anc.step hz _ => hht _ hz
  | _, _, Anc.up hz h => Nat.lt_trans (anc_ht hht h) (hht _ hz)

theorem anc_of_corner {x c : Nat} (hc : c < 3) : ¬ Anc par x c := by
  intro h; have := (anc_helper h).2; unfold IsHelper at this; omega

theorem anc_iff_of_par {x z : Nat} (hz : IsHelper z) (hx : x ≠ par z) :
    Anc par x z ↔ Anc par x (par z) := by
  constructor
  · intro h
    cases h with
    | step _ _ => exact absurd rfl hx
    | up _ h' => exact h'
  · intro h; exact Anc.up hz h

theorem not_anc_of_corner_par {x z : Nat} (hc : par z < 3) : ¬ Anc par x z := by
  intro h
  cases h with
  | step _ hp => unfold IsHelper at hp; omega
  | up _ h' => exact anc_of_corner hc h'

theorem root_iff_of_par {r z : Nat} (hz : IsHelper z) (hw : IsHelper (par z)) :
    Root par r z ↔ Root par r (par z) := by
  constructor
  · intro h
    cases h with
    | base _ hpr hr => unfold IsHelper at hw; omega
    | up _ _ h' => exact h'
  · intro h; exact Root.up hz hw h

theorem root_of_corner_par {r z : Nat} (hz : IsHelper z) (hc : par z < 3) :
    Root par r z ↔ par z = r := by
  constructor
  · intro h
    cases h with
    | base _ hpr _ => exact hpr
    | up _ hw _ => unfold IsHelper at hw; omega
  · intro h; exact Root.base hz h (h ▸ hc)

end

/-! ## The structural clauses are satisfied -/

section
variable {par : Nat → Nat}

theorem helpers_mem {x : Nat} : x ∈ helpers ↔ IsHelper x := by
  unfold helpers IsHelper; rw [List.mem_range'_1]

theorem adj_lt {z w : Nat} (hz : z < 71) (hw : w ∈ adj z) : w < 71 := by
  rw [adj_spec z hz, List.mem_filter, List.mem_range] at hw; exact hw.1

theorem adj_nodup {z : Nat} (hz : z < 71) : (adj z).Nodup := by
  rw [adj_spec z hz]; exact List.nodup_range.filter _

theorem adj_irrefl {z : Nat} (hz : z < 71) : z ∉ adj z := by
  revert z; decide +kernel

theorem mem_pair {α : Type} {c a b : α} : c ∈ [a, b] ↔ c = a ∨ c = b := by simp

/-- Unfolded membership in `genW z w` (all cases at once). -/
theorem mem_genW {z w : Nat} {c : List Nat} (hc : c ∈ genW z w) :
    (w < 3 ∧ ∃ x, IsHelper x ∧ x ≠ z ∧ c = [ln (nP z w), ln (nD z x)]) ∨
    (¬ w < 3 ∧ (c = [ln (nP z w), lp (nD z w)] ∨ c = [ln (nP z w), ln (nD w z)] ∨
      ∃ x, IsHelper x ∧ x ≠ z ∧ x ≠ w ∧
        (c = [ln (nP z w), ln (nD z x), lp (nD w x)] ∨ c = [ln (nP z w), lp (nD z x), ln (nD w x)]))) ∨
    (∃ r, r < 3 ∧ ((w = r ∧ c = [ln (nP z w), lp (nR z r)]) ∨ (w ≠ r ∧ w < 3 ∧ c = [ln (nP z w), ln (nR z r)]) ∨
      (¬ w < 3 ∧ (c = [ln (nP z w), ln (nR z r), lp (nR w r)] ∨ c = [ln (nP z w), lp (nR z r), ln (nR w r)])))) ∨
    (z = 3 ∧ c = [ln (nP z w), if arcB w then lp nPS else ln nPS]) ∨
    (z ≠ 3 ∧ ∃ s, (s = 1 ∨ s = 2) ∧ ((w < 3 ∧ c = [ln (nP z w), ln (nA s z)]) ∨
      (w = 3 ∧ c = [ln (nP z w), if arcB z == (s == 1) then lp (nA s z) else ln (nA s z)]) ∨
      (¬ w < 3 ∧ w ≠ 3 ∧ (c = [ln (nP z w), ln (nA s z), lp (nA s w)] ∨ c = [ln (nP z w), lp (nA s z), ln (nA s w)])))) := by
  unfold genW at hc
  rw [List.mem_append, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · by_cases h1 : w < 3
    · simp only [h1, ↓reduceIte] at hc; rw [List.mem_map] at hc
      obtain ⟨x, hx, rfl⟩ := hc
      rw [List.mem_filter, helpers_mem] at hx
      exact Or.inl ⟨h1, x, hx.1, by simpa using hx.2, rfl⟩
    · simp only [h1, ↓reduceIte] at hc
      refine Or.inr (Or.inl ⟨h1, ?_⟩)
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inl rfl
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inr (Or.inl rfl)
      rw [List.mem_flatMap] at hc
      obtain ⟨x, hx, hc⟩ := hc
      rw [List.mem_filter, helpers_mem] at hx
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hx
      exact Or.inr (Or.inr ⟨x, hx.1, hx.2.1, hx.2.2, mem_pair.mp hc⟩)
  · rw [List.mem_flatMap] at hc
    obtain ⟨r, hr, hc⟩ := hc
    have hr3 : r < 3 := by simp at hr; omega
    refine Or.inr (Or.inr (Or.inl ⟨r, hr3, ?_⟩))
    by_cases e1 : (w == r) = true
    · simp only [e1, ↓reduceIte] at hc
      exact Or.inl ⟨by simpa using e1, List.mem_singleton.mp hc⟩
    · simp only [e1, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases e2 : w < 3
      · simp only [e2, ↓reduceIte] at hc
        exact Or.inr (Or.inl ⟨by simpa using e1, e2, List.mem_singleton.mp hc⟩)
      · simp only [e2, ↓reduceIte] at hc
        exact Or.inr (Or.inr ⟨e2, mem_pair.mp hc⟩)
  · by_cases e1 : (z == 3) = true
    · simp only [e1, ↓reduceIte] at hc
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa using e1, List.mem_singleton.mp hc⟩)))
    · simp only [e1, Bool.false_eq_true, ↓reduceIte] at hc; rw [List.mem_flatMap] at hc
      obtain ⟨s, hs, hc⟩ := hc
      have hs' : s = 1 ∨ s = 2 := by simpa using hs
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by simpa using e1, s, hs', ?_⟩)))
      by_cases e2 : w < 3
      · simp only [e2, ↓reduceIte] at hc
        exact Or.inl ⟨e2, List.mem_singleton.mp hc⟩
      · simp only [e2, ↓reduceIte] at hc
        by_cases e3 : (w == 3) = true
        · simp only [e3, ↓reduceIte] at hc
          exact Or.inr (Or.inl ⟨by simpa using e3, List.mem_singleton.mp hc⟩)
        · simp only [e3, Bool.false_eq_true, ↓reduceIte] at hc
          exact Or.inr (Or.inr ⟨e2, by simpa using e3, mem_pair.mp hc⟩)

theorem sec_helper {s z : Nat} (h : Sec par s z) : IsHelper z ∧ z ≠ 3 := by
  cases h with
  | base hz h3 _ _ => exact ⟨hz, h3⟩
  | up hz h3 _ _ _ => exact ⟨hz, h3⟩

theorem sec_three {s : Nat} : ¬ Sec par s 3 := fun h => (sec_helper h).2 rfl

theorem sec_of_corner_par {s z : Nat} (hc : par z < 3) : ¬ Sec par s z := by
  intro h
  cases h with
  | base _ _ h3 _ => omega
  | up _ _ hw _ _ => unfold IsHelper at hw; omega

theorem sec_iff_par3 {s z : Nat} (hz : IsHelper z) (hz3 : z ≠ 3) (hp : par z = 3) :
    Sec par s z ↔ arcB z = (s == 1) := by
  constructor
  · intro h
    cases h with
    | base _ _ _ ha => exact ha
    | up _ _ _ hw3 _ => exact absurd hp hw3
  · intro ha; exact Sec.base hz hz3 hp ha

theorem sec_iff_of_par {s z : Nat} (hz : IsHelper z) (hz3 : z ≠ 3) (hw : IsHelper (par z))
    (hw3 : par z ≠ 3) : Sec par s z ↔ Sec par s (par z) := by
  constructor
  · intro h
    cases h with
    | base _ _ hp _ => exact absurd hp hw3
    | up _ _ _ _ h' => exact h'
  · intro h; exact Sec.up hz hz3 hw hw3 h

open Classical in
theorem asgP (par : Nat → Nat) {z w : Nat} (hz : z < 71) (hw : w < 128) :
    forestAsg par (nP z w) = decide (par z = w) := by
  rw [Bool.eq_iff_iff, asg_P par hz hw, decide_eq_true_iff]

open Classical in
theorem asgD (par : Nat → Nat) {z x : Nat} (hz : z < 71) (hx : x < 128) :
    forestAsg par (nD z x) = decide (Anc par x z) := by
  rw [Bool.eq_iff_iff, asg_D par hz hx, decide_eq_true_iff]

open Classical in
theorem asgR (par : Nat → Nat) {z r : Nat} (hz : z < 71) (hr : r < 128) :
    forestAsg par (nR z r) = decide (Root par r z) := by
  rw [Bool.eq_iff_iff, asg_R par hz hr, decide_eq_true_iff]

open Classical in
theorem asgA (par : Nat → Nat) {s z : Nat} (hs : s < 3) (hz : z < 128) :
    forestAsg par (nA s z) = decide (Sec par s z) := by
  rw [Bool.eq_iff_iff, asg_A par hs hz, decide_eq_true_iff]

theorem sat2 (b : Nat → Bool) (l1 l2 : Nat) : clauseSat b [l1, l2] = (litTrue b l1 || litTrue b l2) := by
  simp [clauseSat]

theorem sat3 (b : Nat → Bool) (l1 l2 l3 : Nat) :
    clauseSat b [l1, l2, l3] = (litTrue b l1 || litTrue b l2 || litTrue b l3) := by
  simp [clauseSat, Bool.or_assoc]

theorem genW_head {z w : Nat} {c : List Nat} (hc : c ∈ genW z w) : ln (nP z w) ∈ c := by
  rcases mem_genW hc with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl | rfl | ⟨_, _, _, _, rfl | rfl⟩⟩ |
    ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl | rfl⟩⟩ | ⟨_, rfl⟩ |
    ⟨_, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl | rfl⟩⟩ <;> simp

open Classical in
theorem genW_sat (hF : IsRimForest par) {z w : Nat} (hz : IsHelper z) (hw : w ∈ adj z) :
    ∀ c ∈ genW z w, clauseSat (forestAsg par) c = true := by
  intro c hc
  have hz71 : z < 71 := hz.2
  have hw71 : w < 71 := adj_lt hz.2 hw
  have hw128 : w < 128 := by omega
  have hz128 : z < 128 := by omega
  by_cases hp : par z = w
  case neg =>
    apply List.any_eq_true.mpr
    refine ⟨_, genW_head hc, ?_⟩
    rw [litTrue_ln, asgP par hz71 hw128]; simp [hp]
  obtain ⟨_, ht, hht⟩ := hF
  have hP : litTrue (forestAsg par) (ln (nP z w)) = false := by
    rw [litTrue_ln, asgP par hz71 hw128]; simp [hp]
  rcases mem_genW hc with ⟨h3, x, hx, hxz, rfl⟩ | ⟨h3, hc'⟩ | ⟨r, hr, hc'⟩ | ⟨hz3, rfl⟩ | ⟨hz3, s, hs, hc'⟩
  · -- par z is a corner: z has no helper ancestor
    rw [sat2, hP, litTrue_ln, asgD par hz71 (by unfold IsHelper at hx; omega)]
    simp only [Bool.false_or, Bool.not_eq_true', decide_eq_false_iff_not]
    exact not_anc_of_corner_par (hp ▸ h3)
  · have hwH : IsHelper (par z) := by rw [hp]; exact ⟨by omega, hw71⟩
    rcases hc' with rfl | rfl | ⟨x, hx, hxz, hxw, hc''⟩
    · rw [sat2, hP, litTrue_lp, asgD par hz71 hw128]
      simp only [Bool.false_or, decide_eq_true_iff]
      exact hp ▸ Anc.step hz hwH
    · rw [sat2, hP, litTrue_ln, asgD par hw71 hz128]
      simp only [Bool.false_or, Bool.not_eq_true', decide_eq_false_iff_not]
      intro h
      have h1 := anc_ht hht h
      have h2 := hht z hz
      rw [hp] at h2; omega
    · have hx128 : x < 128 := by unfold IsHelper at hx; omega
      have hiff := anc_iff_of_par (par := par) hz (x := x) (by rw [hp]; exact hxw)
      rw [hp] at hiff
      rcases hc'' with rfl | rfl
      · rw [sat3, hP, litTrue_ln, litTrue_lp, asgD par hz71 hx128, asgD par hw71 hx128]
        simp only [Bool.false_or, hiff]; cases decide (Anc par x w) <;> rfl
      · rw [sat3, hP, litTrue_ln, litTrue_lp, asgD par hz71 hx128, asgD par hw71 hx128]
        simp only [Bool.false_or, hiff]; cases decide (Anc par x w) <;> rfl
  · have hr128 : r < 128 := by omega
    rcases hc' with ⟨hwr, rfl⟩ | ⟨hwr, h3, rfl⟩ | ⟨h3, hc''⟩
    · rw [sat2, hP, litTrue_lp, asgR par hz71 hr128]
      simp only [Bool.false_or, decide_eq_true_iff]
      exact Root.base hz (hp.trans hwr) hr
    · rw [sat2, hP, litTrue_ln, asgR par hz71 hr128]
      simp only [Bool.false_or, Bool.not_eq_true', decide_eq_false_iff_not]
      rw [root_of_corner_par hz (hp ▸ h3), hp]; exact hwr
    · have hwH : IsHelper (par z) := by rw [hp]; exact ⟨by omega, hw71⟩
      have hiff := root_iff_of_par (r := r) hz hwH
      rw [hp] at hiff
      rcases hc'' with rfl | rfl
      · rw [sat3, hP, litTrue_ln, litTrue_lp, asgR par hz71 hr128, asgR par hw71 hr128]
        simp only [Bool.false_or, hiff]; cases decide (Root par r w) <;> rfl
      · rw [sat3, hP, litTrue_ln, litTrue_lp, asgR par hz71 hr128, asgR par hw71 hr128]
        simp only [Bool.false_or, hiff]; cases decide (Root par r w) <;> rfl
  · -- z = 3: PS iff par 3 ∈ ARC
    subst hz3
    rw [sat2, hP]
    cases ha : arcB w
    · simp only [Bool.false_eq_true, ↓reduceIte, litTrue_ln, asg_PS, Bool.false_or]
      rw [hp, ha]; rfl
    · simp only [↓reduceIte, litTrue_lp, asg_PS, Bool.false_or]
      rw [hp, ha]
  · have hs3 : s < 3 := by omega
    rcases hc' with ⟨h3, rfl⟩ | ⟨h3, rfl⟩ | ⟨h3, hw3, hc''⟩
    · rw [sat2, hP, litTrue_ln, asgA par hs3 hz128]
      simp only [Bool.false_or, Bool.not_eq_true', decide_eq_false_iff_not]
      exact sec_of_corner_par (hp ▸ h3)
    · have hiff := sec_iff_par3 (s := s) hz hz3 (hp.trans h3)
      rw [sat2, hP]
      cases ha : (arcB z == (s == 1))
      · simp only [Bool.false_eq_true, ↓reduceIte, litTrue_ln, asgA par hs3 hz128, Bool.false_or,
          Bool.not_eq_true', decide_eq_false_iff_not]
        rw [hiff]; intro h; rw [h] at ha; simp at ha
      · simp only [↓reduceIte, litTrue_lp, asgA par hs3 hz128, Bool.false_or, decide_eq_true_iff]
        rw [hiff]; simpa using ha
    · have hwH : IsHelper (par z) := by rw [hp]; exact ⟨by omega, hw71⟩
      have hiff := sec_iff_of_par (s := s) hz hz3 hwH (by rw [hp]; exact hw3)
      rw [hp] at hiff
      rcases hc'' with rfl | rfl
      · rw [sat3, hP, litTrue_ln, litTrue_lp, asgA par hs3 hz128, asgA par hs3 hw128]
        simp only [Bool.false_or, hiff]; cases decide (Sec par s w) <;> rfl
      · rw [sat3, hP, litTrue_ln, litTrue_lp, asgA par hs3 hz128, asgA par hs3 hw128]
        simp only [Bool.false_or, hiff]; cases decide (Sec par s w) <;> rfl

theorem mem_amo (z : Nat) : ∀ (l prev : List Nat), (prev ++ l).Nodup → ∀ c ∈ amo z prev l,
    ∃ w u, w ∈ l ∧ u ∈ prev ++ l ∧ w ≠ u ∧ c = [ln (nP z w), ln (nP z u)]
  | [], _, _, c, hc => by simp [amo] at hc
  | w :: rest, prev, hnd, c, hc => by
    rw [amo, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨u, hu, rfl⟩ | hc
    · refine ⟨w, u, List.mem_cons_self, List.mem_append_left _ hu, ?_, rfl⟩
      intro hwu; subst hwu
      exact (List.nodup_append.mp hnd).2.2 w hu w List.mem_cons_self rfl
    · have hnd' : (prev ++ [w] ++ rest).Nodup := by simpa using hnd
      obtain ⟨w', u', hw', hu', hne, rfl⟩ := mem_amo z rest (prev ++ [w]) hnd' c hc
      exact ⟨w', u', List.mem_cons_of_mem _ hw', by simpa using hu', hne, rfl⟩

open Classical in
theorem genZ_sat (hF : IsRimForest par) {z : Nat} (hz : IsHelper z) :
    ∀ c ∈ genZ z, clauseSat (forestAsg par) c = true := by
  intro c hc
  have hz71 : z < 71 := hz.2
  unfold genZ at hc
  rw [List.mem_append, List.mem_append, List.mem_singleton] at hc
  rcases hc with (rfl | hc) | hc
  · apply List.any_eq_true.mpr
    have hpa := hF.1 z hz
    refine ⟨lp (nP z (par z)), List.mem_map.mpr ⟨par z, hpa, rfl⟩, ?_⟩
    rw [litTrue_lp, asgP par hz71 (by have := adj_lt hz71 hpa; omega)]; simp
  · obtain ⟨w, u, hw, hu, hne, rfl⟩ := mem_amo z (adj z) [] (by simpa using adj_nodup hz71) c hc
    have hw' := adj_lt hz71 hw
    have hu' := adj_lt hz71 (by simpa using hu)
    rw [sat2, litTrue_ln, litTrue_ln, asgP par hz71 (by omega), asgP par hz71 (by omega)]
    by_cases h : par z = w
    · have : ¬ par z = u := fun h' => hne (h.symm.trans h')
      simp [this]
    · simp [h]
  · rw [List.mem_flatMap] at hc
    obtain ⟨w, hw, hc⟩ := hc
    exact genW_sat hF hz hw c hc

open Classical in
/-- **Lemma H1.1 (structural part), in Lean.** A rim forest satisfies every structural clause. -/
theorem forest_struct_sat (hF : IsRimForest par) :
    ∀ c ∈ genStruct, clauseSat (forestAsg par) c = true := by
  intro c hc
  rw [genStruct, List.mem_append, List.mem_flatMap] at hc
  rcases hc with ⟨z, hz, hc⟩ | hc
  · exact genZ_sat hF (helpers_mem.mp hz) c hc
  · simp only [genTail, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp only [clauseSat, List.any_cons, List.any_nil, Bool.or_false, litTrue_ln,
        asgA par (s := 1) (z := 3) (by decide) (by decide)]
      simp [sec_three]
    · simp only [clauseSat, List.any_cons, List.any_nil, Bool.or_false, litTrue_ln,
        asgA par (s := 2) (z := 3) (by decide) (by decide)]
      simp [sec_three]

/-! ## Meaning of a falsified geometric clause (Lemma H1.2, combinatorial half) -/

theorem members_lt {I e z : Nat} (h : z ∈ members I e) : z < 71 := by
  unfold members at h; rw [List.mem_filter, List.mem_range] at h; exact h.1

theorem clauseSat_cons_false (b : Nat → Bool) (l : Nat) (L : List Nat) :
    clauseSat b (l :: L) = false ↔ litTrue b l = false ∧ ∀ x ∈ L, litTrue b x = false := by
  unfold clauseSat
  simp [List.any_eq_false]

open Classical in
theorem edgeClause_false_iff (t : Nat × Nat × Nat × Nat) (hx : t.1 < 71) (hy : t.2.1 < 128) :
    clauseSat (forestAsg par) (edgeClause t) = false ↔
      (par t.1 = t.2.1 ∧ (∀ z ∈ members t.2.2.1 t.1, Anc par t.1 z) ∧
        (∀ z ∈ members t.2.2.2 t.1, ¬ Anc par t.1 z)) := by
  unfold edgeClause
  rw [clauseSat_cons_false, litTrue_ln, asgP par hx hy]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun z hz => ?_, fun z hz => ?_⟩
    · have := h2 _ (List.mem_append_left _ (List.mem_map.mpr ⟨z, hz, rfl⟩))
      rw [litTrue_ln, asgD par (members_lt hz) (by omega)] at this; simpa using this
    · have := h2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨z, hz, rfl⟩))
      rw [litTrue_lp, asgD par (members_lt hz) (by omega)] at this; simpa using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by simpa using h1, fun l hl => ?_⟩
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hl
      rw [litTrue_ln, asgD par (members_lt hz) (by omega)]; simpa using h2 z hz
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hl
      rw [litTrue_lp, asgD par (members_lt hz) (by omega)]; simpa using h3 z hz

open Classical in
theorem hubClause_false_iff (t : Nat × Nat × Nat) (hs : t.1 = 1 ∨ t.1 = 2) :
    clauseSat (forestAsg par) (hubClause t) = false ↔
      (arcB (par 3) = !(t.1 == 1) ∧ (∀ z ∈ members t.2.1 3, Sec par t.1 z) ∧
        (∀ z ∈ members t.2.2 3, ¬ Sec par t.1 z)) := by
  have hs3 : t.1 < 3 := by omega
  unfold hubClause
  rw [clauseSat_cons_false]
  have hhead : litTrue (forestAsg par) (if t.1 == 1 then lp nPS else ln nPS) = false ↔
      arcB (par 3) = !(t.1 == 1) := by
    by_cases h1 : (t.1 == 1) = true
    · simp only [h1, ↓reduceIte, litTrue_lp, asg_PS, Bool.not_true]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, litTrue_ln, asg_PS]
      simp only [Bool.not_eq_true] at h1
      cases arcB (par 3) <;> simp
  rw [hhead]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun z hz => ?_, fun z hz => ?_⟩
    · have := h2 _ (List.mem_append_left _ (List.mem_map.mpr ⟨z, hz, rfl⟩))
      rw [litTrue_ln, asgA par hs3 (by have := members_lt hz; omega)] at this; simpa using this
    · have := h2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨z, hz, rfl⟩))
      rw [litTrue_lp, asgA par hs3 (by have := members_lt hz; omega)] at this; simpa using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun l hl => ?_⟩
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hl
      rw [litTrue_ln, asgA par hs3 (by have := members_lt hz; omega)]; simpa using h2 z hz
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hl
      rw [litTrue_lp, asgA par hs3 (by have := members_lt hz; omega)]; simpa using h3 z hz

/-- Bounds of the tag data. -/
theorem edgeTags_bounds : ∀ t ∈ edgeTags, t.1 < 71 ∧ t.2.1 < 71 := by decide +kernel

theorem hubTags_bounds : ∀ t ∈ hubTags, t.1 = 1 ∨ t.1 = 2 := by decide +kernel

end

end ConvexUnfolding.SectionI.H1Cert
