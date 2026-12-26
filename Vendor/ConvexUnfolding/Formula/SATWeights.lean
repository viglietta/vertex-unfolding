module

public import ConvexUnfolding.Formula.SATEncoding

/-!
# Actual integer weight lists for the SAT encoding

`SubsetSum` is ordinary indexed subset sum: every list entry has an independent
Boolean selector. Truth rows, slack rows, and the excluded balancing row are
compiled to such a list without any hypothesis about a satisfying assignment.
-/

@[expose] public section

namespace ConvexUnfolding.SATWeights

open Complexity.SAT ConvexUnfolding.Radix ConvexUnfolding.FiniteSum
open ConvexUnfolding.SATEncoding

/-- The weighted sum selected by the Boolean list, stopping when either input list ends. -/
def choose : List Nat → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | w :: ws, b :: bs => b.toNat * w + choose ws bs

/-- An independent Boolean choice for every indexed weight, whose selected sum is the target. -/
def SubsetSum (weights : List Nat) (target : Nat) : Prop :=
  ∃ bits : List Bool, bits.length = weights.length ∧ choose weights bits = target

/-- Flatten each ordered pair of weights to its first entry followed by its second. -/
def pairWeights : List (Nat × Nat) → List Nat
  | [] => []
  | w :: ws => w.1 :: w.2 :: pairWeights ws

def pairBits : List Slack → List Bool
  | [] => []
  | b :: bs => b.1 :: b.2 :: pairBits bs

def pairValue : List (Nat × Nat) → List Slack → Nat
  | [], _ => 0
  | _, [] => 0
  | w :: ws, b :: bs => b.1.toNat * w.1 + b.2.toNat * w.2 + pairValue ws bs

def PairSubsetSum (rows : List (Nat × Nat)) (target : Nat) : Prop :=
  ∃ bits : List Slack, bits.length = rows.length ∧ pairValue rows bits = target

theorem pairWeights_length (rows : List (Nat × Nat)) :
    (pairWeights rows).length = 2 * rows.length := by
  induction rows with
  | nil => rfl
  | cons w ws ih => simp [pairWeights, ih]; omega

theorem pairBits_length (bits : List Slack) : (pairBits bits).length = 2 * bits.length := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp [pairBits, ih]; omega

theorem choose_pairs (rows : List (Nat × Nat)) (bits : List Slack) :
    choose (pairWeights rows) (pairBits bits) = pairValue rows bits := by
  induction rows generalizing bits with
  | nil => rfl
  | cons w ws ih =>
      cases bits with
      | nil => rfl
      | cons b bs => simp [pairWeights, pairBits, choose, pairValue, ih, Nat.add_assoc]

theorem bits_group {n : Nat} {bits : List Bool} (hlen : bits.length = 2 * n) :
    ∃ pairs : List Slack, pairs.length = n ∧ pairBits pairs = bits := by
  induction n generalizing bits with
  | zero =>
      have h : bits = [] := List.eq_nil_of_length_eq_zero hlen
      subst bits
      exact ⟨[], rfl, rfl⟩
  | succ n ih =>
      cases bits with
      | nil => simp at hlen
      | cons a bs =>
          cases bs with
          | nil => simp at hlen; omega
          | cons b bs =>
              have ht : bs.length = 2 * n := by simp at hlen; omega
              obtain ⟨pairs, hp, he⟩ := ih ht
              exact ⟨(a,b)::pairs, by simp [hp], by simp [pairBits, he]⟩

theorem subset_pairs_iff (rows : List (Nat × Nat)) (target : Nat) :
    SubsetSum (pairWeights rows) target ↔ PairSubsetSum rows target := by
  constructor
  · rintro ⟨bits, hlen, hsum⟩
    obtain ⟨pairs, hp, he⟩ := bits_group (hlen.trans (pairWeights_length rows))
    subst bits
    exact ⟨pairs, hp, (choose_pairs rows pairs).symm.trans hsum⟩
  · rintro ⟨pairs, hp, hsum⟩
    refine ⟨pairBits pairs, ?_, (choose_pairs rows pairs).trans hsum⟩
    simp [pairBits_length, pairWeights_length, hp]

theorem list_split {α : Type} {xs : List α} {a b : Nat} (h : xs.length = a + b) :
    ∃ ys zs : List α, ys.length = a ∧ zs.length = b ∧ xs = ys ++ zs := by
  induction a generalizing xs with
  | zero => exact ⟨[], xs, rfl, by simpa using h, rfl⟩
  | succ a ih =>
      cases xs with
      | nil => simp at h; omega
      | cons x xs =>
          have ht : xs.length = a + b := by simp at h; omega
          obtain ⟨ys, zs, hy, hz, he⟩ := ih ht
          exact ⟨x::ys, zs, by simp [hy], hz, by simp [he]⟩

theorem pairValue_append {rows : List (Nat × Nat)} {bits : List Slack}
    (hlen : bits.length = rows.length) (more : List (Nat × Nat)) (rest : List Slack) :
    pairValue (rows ++ more) (bits ++ rest) = pairValue rows bits + pairValue more rest := by
  induction rows generalizing bits with
  | nil =>
      have hb : bits = [] := List.eq_nil_of_length_eq_zero hlen
      subst bits
      simp [pairValue]
  | cons w ws ih =>
      cases bits with
      | nil => simp at hlen
      | cons b bs =>
          have ht : bs.length = ws.length := by simpa using hlen
          simp [pairValue, ih ht, Nat.add_assoc]

theorem pairValue_maps {α : Type} (xs : List α) (weights : α → Nat × Nat)
    (bits : α → Slack) :
    pairValue (xs.map weights) (xs.map bits) = total xs (fun x =>
      (bits x).1.toNat * (weights x).1 + (bits x).2.toNat * (weights x).2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pairValue, total, ih]

theorem choices_as_functions {variables : List Nat} (hnd : variables.Nodup)
    {bits : List Slack} (hlen : bits.length = variables.length) :
    ∃ yes no : Selection, variables.map (fun i => (yes i, no i)) = bits := by
  induction variables generalizing bits with
  | nil =>
      have hb : bits = [] := List.eq_nil_of_length_eq_zero hlen
      subst bits
      exact ⟨fun _ => false, fun _ => false, rfl⟩
  | cons v vs ih =>
      cases bits with
      | nil => simp at hlen
      | cons b bs =>
          have ht : bs.length = vs.length := by simpa using hlen
          obtain ⟨yes, no, he⟩ := ih (List.nodup_cons.mp hnd).2 ht
          let yes' : Selection := fun i => if i = v then b.1 else yes i
          let no' : Selection := fun i => if i = v then b.2 else no i
          refine ⟨yes', no', ?_⟩
          have htail : vs.map (fun i => (yes' i, no' i)) = vs.map (fun i => (yes i, no i)) := by
            apply List.map_congr_left
            intro i hi
            have hn : i ≠ v := by
              intro heq
              subst i
              exact (List.nodup_cons.mp hnd).1 hi
            simp [yes', no', hn]
          simp [yes', no', htail, he]

/-- For each variable, the ordered false-choice and true-choice scalar weights. -/
def truthRows (variables : List Nat) (f : CNF) : List (Nat × Nat) :=
  variables.map (fun i => (truthWeight variables f i false, truthWeight variables f i true))

/-- Multiply both entries in every ordered weight pair by `k`. -/
def scaleRows (k : Nat) (rows : List (Nat × Nat)) : List (Nat × Nat) :=
  rows.map (fun w => (k * w.1, k * w.2))

-- The explicit recursor avoids module-local sharing of generated match helpers.
/-- One pair of optional weights `(8^j, 2*8^j)` for each clause position. -/
def slackRows : Nat → List (Nat × Nat) :=
  Nat.rec [] (fun _ rows => (1,2) :: scaleRows 8 rows)

@[simp] theorem slackRows_zero : slackRows 0 = [] := rfl

@[simp] theorem slackRows_succ (n : Nat) :
    slackRows (n + 1) = (1,2) :: scaleRows 8 (slackRows n) := rfl

theorem slackRows_length (n : Nat) : (slackRows n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [scaleRows, ih]

theorem pairValue_scale (k : Nat) (rows : List (Nat × Nat)) (bits : List Slack) :
    pairValue (scaleRows k rows) bits = k * pairValue rows bits := by
  induction rows generalizing bits with
  | nil => simp [scaleRows, pairValue]
  | cons w ws ih =>
      cases bits with
      | nil => simp [scaleRows, pairValue]
      | cons b bs =>
          change b.1.toNat * (k * w.1) + b.2.toNat * (k * w.2) + pairValue (scaleRows k ws) bs =
            k * (b.1.toNat * w.1 + b.2.toNat * w.2 + pairValue ws bs)
          rw [ih]
          simp [Nat.mul_add, Nat.mul_left_comm]

theorem pairValue_slackRows {n : Nat} {bits : List Slack} (hlen : bits.length = n) :
    pairValue (slackRows n) bits = slackValue bits := by
  induction n generalizing bits with
  | zero =>
      have hb : bits = [] := List.eq_nil_of_length_eq_zero hlen
      subst bits
      rfl
  | succ n ih =>
      cases bits with
      | nil => simp at hlen
      | cons b bs =>
          have ht : bs.length = n := by simpa using hlen
          simp [pairValue, pairValue_scale, ih ht, slackValue, value,
            Nat.mul_comm, Nat.add_assoc]

/-- All variable-choice pairs followed by the clause-slack pairs. -/
def rawRows (variables : List Nat) (f : CNF) : List (Nat × Nat) :=
  truthRows variables f ++ slackRows f.length

/-- The flat list of variable-choice and clause-slack weights before balancing. -/
def rawWeights (variables : List Nat) (f : CNF) : List Nat :=
  pairWeights (rawRows variables f)

/-- The natural-number value of the base-eight target digits. -/
def target (variables : List Nat) (f : CNF) : Nat := value 8 (targetDigits variables f)

theorem raw_subset_iff_weighted {variables : List Nat} (hnd : variables.Nodup) (f : CNF) :
    SubsetSum (rawWeights variables f) (target variables f) ↔ HasWeightedSelection variables f := by
  rw [rawWeights, subset_pairs_iff]
  constructor
  · rintro ⟨bits, hlen, hsum⟩
    have hs : bits.length = variables.length + f.length := by
      simpa [rawRows, truthRows, slackRows_length] using hlen
    obtain ⟨bs, ss, hb, hss, he⟩ := list_split hs
    obtain ⟨no, yes, hy⟩ := choices_as_functions hnd hb
    subst bits
    rw [rawRows, pairValue_append (by simpa [truthRows] using hb),
      ← hy, truthRows, pairValue_maps, pairValue_slackRows hss] at hsum
    refine ⟨yes, no, ss, hss, ?_⟩
    simpa [selectedWeight, target, Nat.add_comm] using hsum
  · rintro ⟨yes, no, ss, hlen, hsum⟩
    refine ⟨variables.map (fun i => (no i, yes i)) ++ ss, ?_, ?_⟩
    · simp [rawRows, truthRows, slackRows_length, hlen]
    · rw [rawRows, pairValue_append (by simp [truthRows]), truthRows,
        pairValue_maps, pairValue_slackRows hlen]
      simpa [selectedWeight, target, Nat.add_comm] using hsum

/-- An ordinary scalar subset-sum instance, with independent choices for every entry. -/
theorem exactThree_raw_subset_iff {f : CNF} (hf : IsExactThreeCNF f) :
    SubsetSum (rawWeights (List.range (variableBound f)) f)
      (target (List.range (variableBound f)) f) ↔ Satisfiable f := by
  exact (raw_subset_iff_weighted List.nodup_range f).trans (exactThree_weights_iff hf)

/-! ## Balancing and size contract -/

/-- The base-eight value with one in every clause digit and no variable digits. -/
def clauseUnit (f : CNF) : Nat := value 8 (List.replicate f.length 1)

def variableBlock (variables : List Nat) (f : CNF) : Nat :=
  8 ^ f.length * value 8 (List.replicate variables.length 1)

/-- The extra weight `T + 2C`, excluded from every target subset and making the total `3T`. -/
def balancer (variables : List Nat) (f : CNF) : Nat := target variables f + 2 * clauseUnit f

/-- The ordered raw weights followed by the single balancing weight. -/
def balancedWeights (variables : List Nat) (f : CNF) : List Nat :=
  rawWeights variables f ++ [balancer variables f]

theorem value_replicate (n k : Nat) :
    value 8 (List.replicate n k) = k * value 8 (List.replicate n 1) := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
      simp [List.replicate_succ, value, ih, Nat.mul_add, Nat.mul_left_comm]

theorem target_eq (variables : List Nat) (f : CNF) :
    target variables f = variableBlock variables f + 4 * clauseUnit f := by
  simp only [target, targetDigits, value_append, List.length_replicate,
    value_replicate f.length 4, clauseUnit, variableBlock]
  omega

theorem clauseUnit_pos {f : CNF} (hf : f ≠ []) : 0 < clauseUnit f := by
  cases f with
  | nil => contradiction
  | cons c f => simp [clauseUnit, List.replicate_succ, value]; omega

theorem balancer_gt {variables : List Nat} {f : CNF} (hf : f ≠ []) :
    target variables f < balancer variables f := by
  have hp := clauseUnit_pos hf
  unfold balancer
  omega

theorem choose_append {weights : List Nat} {bits : List Bool}
    (hlen : bits.length = weights.length) (more : List Nat) (rest : List Bool) :
    choose (weights ++ more) (bits ++ rest) = choose weights bits + choose more rest := by
  induction weights generalizing bits with
  | nil =>
      have hb : bits = [] := List.eq_nil_of_length_eq_zero hlen
      subst bits
      simp [choose]
  | cons w ws ih =>
      cases bits with
      | nil => simp at hlen
      | cons b bs =>
          have ht : bs.length = ws.length := by simpa using hlen
          simp [choose, ih ht, Nat.add_assoc]

theorem subset_append_large {weights : List Nat} {target extra : Nat} (he : target < extra) :
    SubsetSum (weights ++ [extra]) target ↔ SubsetSum weights target := by
  constructor
  · rintro ⟨bits, hlen, hsum⟩
    have hl : bits.length = weights.length + 1 := by simpa using hlen
    obtain ⟨bs, rest, hb, hr, hsplit⟩ := list_split hl
    cases rest with
    | nil => simp at hr
    | cons b tail =>
        have ht : tail = [] := List.eq_nil_of_length_eq_zero (by simpa using hr)
        subst tail
        subst bits
        rw [choose_append hb] at hsum
        cases b with
        | false => exact ⟨bs, hb, by simpa [choose] using hsum⟩
        | true => simp [choose] at hsum; omega
  · rintro ⟨bits, hlen, hsum⟩
    exact ⟨bits ++ [false], by simp [hlen], by simp [choose_append hlen, choose, hsum]⟩

/-- Adding the balancing row preserves the exact SAT semantics. -/
theorem exactThree_balanced_subset_iff {f : CNF} (hf : IsExactThreeCNF f) (hne : f ≠ []) :
    SubsetSum (balancedWeights (List.range (variableBound f)) f)
      (target (List.range (variableBound f)) f) ↔ Satisfiable f := by
  exact (subset_append_large (balancer_gt hne)).trans (exactThree_raw_subset_iff hf)

theorem pairValue_all (rows : List (Nat × Nat)) :
    pairValue rows (List.replicate rows.length (true,true)) = (pairWeights rows).sum := by
  induction rows with
  | nil => rfl
  | cons w ws ih => simp [pairValue, pairWeights, List.replicate_succ, ih, Nat.add_assoc]

theorem raw_sum_eq_all (variables : List Nat) (f : CNF) :
    (rawWeights variables f).sum =
      selectedWeight (fun _ => true) (fun _ => true)
        (List.replicate f.length (true,true)) variables f := by
  have hall := pairValue_all (rawRows variables f)
  have hbits : List.replicate (rawRows variables f).length (true,true) =
      variables.map (fun _ => (true,true)) ++ List.replicate f.length (true,true) := by
    simp [rawRows, truthRows, slackRows_length, List.map_const', List.replicate_append_replicate]
  rw [hbits, rawRows, pairValue_append (by simp [truthRows]), truthRows, pairValue_maps,
    pairValue_slackRows (by simp)] at hall
  simpa [rawWeights, rawRows, truthRows, selectedWeight, Nat.add_comm] using hall.symm

theorem countSelected_all (c : Clause) :
    countSelected (fun _ => true) (fun _ => true) c = c.length := by
  induction c with
  | nil => rfl
  | cons l c ih =>
      cases h : l.positive <;> simp [countSelected, picked, h, ih, Nat.add_comm]

theorem clauseDigits_all {f : CNF} (hf : IsExactThreeCNF f) :
    clauseDigits (fun _ => true) (fun _ => true) f
      (List.replicate f.length (true,true)) = List.replicate f.length 6 := by
  induction f with
  | nil => rfl
  | cons c f ih =>
      have hc := (hf c (by simp)).1
      have ht : IsExactThreeCNF f := by intro d hd; exact hf d (by simp [hd])
      simp [List.replicate_succ, clauseDigits, countSelected_all, hc, ih ht]

theorem raw_sum_eq {variables : List Nat} (hnd : variables.Nodup) {f : CNF}
    (hc : Covers variables f) (hf : IsExactThreeCNF f) :
    (rawWeights variables f).sum = 2 * variableBlock variables f + 6 * clauseUnit f := by
  rw [raw_sum_eq_all, selectedWeight_eq_value _ _ hnd hc (by simp)]
  have hv : variableDigits (fun _ => true) (fun _ => true) variables =
      List.replicate variables.length 2 := by simp [variableDigits, List.map_const']
  rw [selectedDigits, clauseDigits_all hf, hv, value_append]
  simp only [List.length_replicate, value_replicate f.length 6,
    value_replicate variables.length 2, clauseUnit, variableBlock]
  simp [Nat.mul_left_comm, Nat.add_comm]

theorem balanced_total {variables : List Nat} (hnd : variables.Nodup) {f : CNF}
    (hc : Covers variables f) (hf : IsExactThreeCNF f) :
    (balancedWeights variables f).sum = 3 * target variables f := by
  simp only [balancedWeights, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [raw_sum_eq hnd hc hf, balancer, target_eq]
  omega

theorem balanced_length (variables : List Nat) (f : CNF) :
    (balancedWeights variables f).length = 2 * (variables.length + f.length) + 1 := by
  simp [balancedWeights, rawWeights, pairWeights_length, rawRows, truthRows, slackRows_length]

theorem target_lt_eight (variables : List Nat) (f : CNF) :
    target variables f < 8 ^ (variables.length + f.length) := by
  have h := value_lt_pow (by decide : 0 < 8) (targetDigits variables f) (targetDigits_bounded variables f)
  simpa [targetDigits, target, Nat.add_comm] using h

theorem eight_pow_lt_four (d : Nat) : 8 ^ d < 4 ^ (2 * d + 1) := by
  have h := Nat.pow_le_pow_left (by decide : 8 ≤ 16) d
  have he : (16 : Nat) ^ d = 4 ^ (2 * d) := by rw [Nat.pow_mul]
  rw [he] at h
  have hp : 0 < (4 : Nat) ^ (2 * d) := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  omega

theorem target_lt_four (variables : List Nat) (f : CNF) :
    target variables f < 4 ^ (balancedWeights variables f).length := by
  rw [balanced_length]
  exact Nat.lt_trans (target_lt_eight variables f) (eight_pow_lt_four _)

theorem variableUnitWeight_pos {variables : List Nat} {i : Nat} (hi : i ∈ variables) :
    0 < variableUnitWeight variables i := by
  induction variables with
  | nil => simp at hi
  | cons v vs ih =>
      rcases List.mem_cons.mp hi with he | ht
      · subst i
        simp [variableUnitWeight, value]
        omega
      · have hp := ih ht
        change 0 < (if v = i then 1 else 0) + 8 * variableUnitWeight vs i
        omega

theorem truthWeight_pos {variables : List Nat} {i : Nat} (hi : i ∈ variables)
    (f : CNF) (b : Bool) : 0 < truthWeight variables f i b := by
  have hu := variableUnitWeight_pos hi
  have hp : 0 < 8 ^ f.length := Nat.pow_pos (by decide)
  have hm := Nat.mul_pos hp hu
  unfold truthWeight
  omega

theorem pairWeights_positive {rows : List (Nat × Nat)}
    (hp : ∀ w ∈ rows, 0 < w.1 ∧ 0 < w.2) :
    ∀ w ∈ pairWeights rows, 0 < w := by
  induction rows with
  | nil => simp [pairWeights]
  | cons w ws ih =>
      have hw := hp w (by simp)
      have ht : ∀ v ∈ ws, 0 < v.1 ∧ 0 < v.2 := by intro v hv; exact hp v (by simp [hv])
      intro v hv
      rcases List.mem_cons.mp hv with he | hv
      · simpa [he] using hw.1
      · rcases List.mem_cons.mp hv with he | hv
        · simpa [he] using hw.2
        · exact ih ht v hv

theorem slackRows_positive (n : Nat) : ∀ w ∈ slackRows n, 0 < w.1 ∧ 0 < w.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      intro w hw
      rcases List.mem_cons.mp hw with he | hw
      · subst w; decide
      · obtain ⟨v, hv, he⟩ := List.mem_map.mp hw
        subst w
        have hp := ih v hv
        exact ⟨Nat.mul_pos (by decide) hp.1, Nat.mul_pos (by decide) hp.2⟩

theorem rawWeights_positive (variables : List Nat) (f : CNF) :
    ∀ w ∈ rawWeights variables f, 0 < w := by
  apply pairWeights_positive
  intro w hw
  rcases List.mem_append.mp hw with ht | hs
  · obtain ⟨i, hi, he⟩ := List.mem_map.mp ht
    subst w
    exact ⟨truthWeight_pos hi f false, truthWeight_pos hi f true⟩
  · exact slackRows_positive f.length w hs

theorem balancedWeights_positive (variables : List Nat) {f : CNF} (hne : f ≠ []) :
    ∀ w ∈ balancedWeights variables f, 0 < w := by
  intro w hw
  rcases List.mem_append.mp hw with hraw | hbal
  · exact rawWeights_positive variables f w hraw
  · have he : w = balancer variables f := by simpa using hbal
    subst w
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (balancer_gt hne)

/-- Every arithmetic hypothesis of the generalized geometric constructor. -/
theorem exactThree_balanced_contract {f : CNF} (hf : IsExactThreeCNF f) (hne : f ≠ []) :
    let vars := List.range (variableBound f)
    let weights := balancedWeights vars f
    let T := target vars f
    3 ≤ weights.length ∧ (∀ w ∈ weights, 0 < w) ∧ weights.sum = 3 * T ∧
      0 < T ∧ T < 4 ^ weights.length := by
  dsimp
  refine ⟨?_, balancedWeights_positive _ hne,
    balanced_total List.nodup_range (variableBound_covers f) hf, ?_, target_lt_four _ f⟩
  · rw [balanced_length]
    cases f with
    | nil => contradiction
    | cons c f => simp; omega
  · rw [target_eq]
    have hp := clauseUnit_pos hne
    omega

end ConvexUnfolding.SATWeights
