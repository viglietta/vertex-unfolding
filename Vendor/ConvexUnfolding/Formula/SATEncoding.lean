module

public import ConvexUnfolding.Util.Radix
public import ConvexUnfolding.Util.FiniteSum
public import Complexity.SATVariants

/-!
# Exactly-three-CNF and carry-free subset-selection columns

The clauses and literal semantics are those of the supplied NP-completeness
foundation. Truth and falsehood rows are selected independently; the variable
columns force exactly one row per variable. Optional slack columns 1 and 2
make a clause target of four equivalent to at least one satisfied literal.

The theorems prove complete CNF semantic equivalence for both the carry-free
columns and their scalar row-weight compilation. `SATWeights` flattens the rows
to ordinary indexed subset sum, and `SATWord` handles the full binary language.
A concrete polynomial-time machine remains a separate obligation.
-/

@[expose] public section

namespace ConvexUnfolding.SATEncoding

open Complexity.SAT
open ConvexUnfolding.Radix
open ConvexUnfolding.FiniteSum

abbrev Selection := Nat → Bool
abbrev Slack := Bool × Bool

/-- An arbitrary selection of the truth/falsehood row named by a literal. -/
def picked (yes no : Selection) (l : Literal) : Bool :=
  if l.positive then yes l.var else no l.var

def countSelected (yes no : Selection) : Clause → Nat
  | [] => 0
  | l :: c => (picked yes no l).toNat + countSelected yes no c

theorem countSelected_le_length (yes no : Selection) (c : Clause) :
    countSelected yes no c ≤ c.length := by
  induction c with
  | nil => simp [countSelected]
  | cons l c ih =>
      cases h : picked yes no l <;> simp [countSelected, h] <;> omega

theorem picked_assignment (a : Assignment) (l : Literal) :
    picked a (fun i => !(a i)) l = evalLiteral a l := by
  cases h : l.positive <;> simp [picked, evalLiteral, h]

theorem count_assignment_pos_iff (a : Assignment) (c : Clause) :
    0 < countSelected a (fun i => !(a i)) c ↔ evalClause a c = true := by
  induction c with
  | nil => simp [countSelected]
  | cons l c ih =>
      simp only [countSelected, picked_assignment, evalClause_cons,
        Bool.or_eq_true]
      cases h : evalLiteral a l <;> simp [ih] <;> omega

/-- One slack pair for each clause; unequal lengths are rejected separately. -/
def clauseDigits (yes no : Selection) : CNF → List Slack → List Nat
  | [], _ => []
  | _, [] => []
  | c :: f, s :: ss =>
      (countSelected yes no c + s.1.toNat + 2 * s.2.toNat) ::
        clauseDigits yes no f ss

def variableDigits (yes no : Selection) (variables : List Nat) : List Nat :=
  variables.map (fun i => (yes i).toNat + (no i).toNat)

def selectedDigits (yes no : Selection) (slacks : List Slack)
    (variables : List Nat) (f : CNF) : List Nat :=
  clauseDigits yes no f slacks ++ variableDigits yes no variables

/-- Least-significant-first base-eight target: clause digits four, then variable digits one. -/
def targetDigits (variables : List Nat) (f : CNF) : List Nat :=
  List.replicate f.length 4 ++ List.replicate variables.length 1

/-- Every literal's variable occurs in the supplied variable column list. -/
def Covers (variables : List Nat) (f : CNF) : Prop :=
  ∀ c ∈ f, ∀ l ∈ c, l.var ∈ variables

def HasColumnSelection (variables : List Nat) (f : CNF) : Prop :=
  ∃ yes no : Selection, ∃ slacks : List Slack,
    slacks.length = f.length ∧
    value 8 (selectedDigits yes no slacks variables f) = value 8 (targetDigits variables f)

theorem clauseDigits_length (yes no : Selection) {f : CNF} {slacks : List Slack}
    (hlen : slacks.length = f.length) :
    (clauseDigits yes no f slacks).length = f.length := by
  induction f generalizing slacks with
  | nil => simp [clauseDigits]
  | cons c f ih =>
      cases slacks with
      | nil => simp at hlen
      | cons s ss =>
          have hs : ss.length = f.length := by simpa using hlen
          simp [clauseDigits, ih hs]

theorem clauseDigits_bounded (yes no : Selection) {f : CNF}
    (hf : IsThreeCNF f) (slacks : List Slack) :
    Bounded 8 (clauseDigits yes no f slacks) := by
  induction f generalizing slacks with
  | nil => simp [clauseDigits, Bounded]
  | cons c f ih =>
      cases slacks with
      | nil => simp [clauseDigits, Bounded]
      | cons s ss =>
          have hc : c.length ≤ 3 := hf c (by simp)
          have ht : IsThreeCNF f := by
            intro d hd
            exact hf d (by simp [hd])
          have hk : countSelected yes no c ≤ 3 :=
            Nat.le_trans (countSelected_le_length yes no c) hc
          intro digit hdigit
          simp only [clauseDigits, List.mem_cons] at hdigit
          rcases hdigit with h | h
          · subst digit
            exact clause_column_below_eight hk s.1 s.2
          · exact ih ht ss digit h

theorem variableDigits_bounded (yes no : Selection) (variables : List Nat) :
    Bounded 8 (variableDigits yes no variables) := by
  intro digit hdigit
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hdigit
  cases hy : yes i <;> cases hn : no i <;> simp

theorem targetDigits_bounded (variables : List Nat) (f : CNF) :
    Bounded 8 (targetDigits variables f) := by
  intro digit hdigit
  simp only [targetDigits, List.mem_append] at hdigit
  rcases hdigit with h | h
  · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
    decide
  · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
    decide

theorem selectedDigits_bounded (yes no : Selection) (variables : List Nat)
    {f : CNF} (hf : IsThreeCNF f) (slacks : List Slack) :
    Bounded 8 (selectedDigits yes no slacks variables f) := by
  intro digit hdigit
  rcases List.mem_append.mp hdigit with h | h
  · exact clauseDigits_bounded yes no hf slacks digit h
  · exact variableDigits_bounded yes no variables digit h

theorem append_eq_parts {α : Type} {a b c d : List α}
    (hlen : a.length = c.length) (h : a ++ b = c ++ d) : a = c ∧ b = d := by
  exact List.append_inj h hlen

theorem variable_complement {yes no : Selection} {variables : List Nat}
    (h : variableDigits yes no variables = List.replicate variables.length 1) :
    ∀ i ∈ variables, no i = !(yes i) := by
  induction variables with
  | nil => simp
  | cons v vs ih =>
      have hh : (yes v).toNat + (no v).toNat = 1 ∧
          variableDigits yes no vs = List.replicate vs.length 1 := by
        simpa [variableDigits, List.replicate_succ] using h
      intro i hi
      rcases List.mem_cons.mp hi with hi | hi
      · subst i
        cases hy : yes v <;> cases hn : no v <;> simp_all
      · exact ih hh.2 i hi

theorem countSelected_congr_assignment {yes no : Selection} {variables : List Nat}
    (hcomp : ∀ i ∈ variables, no i = !(yes i)) {c : Clause}
    (hc : ∀ l ∈ c, l.var ∈ variables) :
    countSelected yes no c = countSelected yes (fun i => !(yes i)) c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
      have hv : l.var ∈ variables := hc l (by simp)
      have ht : ∀ k ∈ c, k.var ∈ variables := by
        intro k hk
        exact hc k (by simp [hk])
      simp only [countSelected]
      rw [ih ht]
      cases h : l.positive <;> simp [picked, h, hcomp l.var hv]

theorem clauseDigits_positive {yes no : Selection} {f : CNF} {slacks : List Slack}
    (hlen : slacks.length = f.length)
    (hd : clauseDigits yes no f slacks = List.replicate f.length 4) :
    ∀ c ∈ f, 0 < countSelected yes no c := by
  induction f generalizing slacks with
  | nil => simp
  | cons c f ih =>
      cases slacks with
      | nil => simp at hlen
      | cons s ss =>
          have htlen : ss.length = f.length := by simpa using hlen
          have hh : countSelected yes no c + s.1.toNat + 2 * s.2.toNat = 4 ∧
              clauseDigits yes no f ss = List.replicate f.length 4 := by
            simpa [clauseDigits, List.replicate_succ] using hd
          intro d hdmem
          rcases List.mem_cons.mp hdmem with h | h
          · subst d
            cases ha : s.1 <;> cases hb : s.2 <;> simp_all <;> omega
          · exact ih htlen hh.2 d h

theorem clauseDigits_exist (yes no : Selection) {f : CNF}
    (hf : IsThreeCNF f) (hp : ∀ c ∈ f, 0 < countSelected yes no c) :
    ∃ slacks : List Slack, slacks.length = f.length ∧
      clauseDigits yes no f slacks = List.replicate f.length 4 := by
  induction f with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons c f ih =>
      have ht : IsThreeCNF f := by
        intro d hd
        exact hf d (by simp [hd])
      have hpt : ∀ d ∈ f, 0 < countSelected yes no d := by
        intro d hd
        exact hp d (by simp [hd])
      obtain ⟨ss, hlen, hcols⟩ := ih ht hpt
      have hk : countSelected yes no c ≤ 3 :=
        Nat.le_trans (countSelected_le_length yes no c) (hf c (by simp))
      obtain ⟨a, b, hab⟩ := (clause_slack_iff hk).mpr (hp c (by simp))
      refine ⟨(a,b)::ss, ?_, ?_⟩
      · simp [hlen]
      · simp [clauseDigits, hab, hcols, List.replicate_succ]

theorem variableDigits_assignment (a : Assignment) (variables : List Nat) :
    variableDigits a (fun i => !(a i)) variables = List.replicate variables.length 1 := by
  induction variables with
  | nil => rfl
  | cons v vs ih =>
      cases h : a v <;> simp [variableDigits, h, List.replicate_succ] at *
      all_goals simpa using ih

/-- Complete semantics of arbitrary carry-free truth/falsehood/slack selections. -/
theorem column_selection_iff_satisfiable {variables : List Nat} {f : CNF}
    (hf : IsThreeCNF f) (hcovers : Covers variables f) :
    HasColumnSelection variables f ↔ Satisfiable f := by
  constructor
  · rintro ⟨yes, no, slacks, hlen, hvalue⟩
    have hlength : (selectedDigits yes no slacks variables f).length =
        (targetDigits variables f).length := by
      simp [selectedDigits, targetDigits, variableDigits, clauseDigits_length yes no hlen]
    have hdigits := value_injective_of_bounded hlength
      (selectedDigits_bounded yes no variables hf slacks) (targetDigits_bounded variables f) hvalue
    have hp := append_eq_parts (by simpa using clauseDigits_length yes no hlen) hdigits
    have hcomp := variable_complement hp.2
    have hpositive := clauseDigits_positive hlen hp.1
    refine ⟨yes, ?_⟩
    apply List.all_eq_true.mpr
    intro c hcmem
    apply (count_assignment_pos_iff yes c).mp
    rw [← countSelected_congr_assignment hcomp (hcovers c hcmem)]
    exact hpositive c hcmem
  · rintro ⟨a, ha⟩
    have hp : ∀ c ∈ f, 0 < countSelected a (fun i => !(a i)) c := by
      intro c hc
      apply (count_assignment_pos_iff a c).mpr
      exact List.all_eq_true.mp ha c hc
    obtain ⟨ss, hlen, hd⟩ := clauseDigits_exist a (fun i => !(a i)) hf hp
    refine ⟨a, (fun i => !(a i)), ss, hlen, ?_⟩
    simp [selectedDigits, targetDigits, hd, variableDigits_assignment]

theorem variableBound_covers (f : CNF) : Covers (List.range (variableBound f)) f := by
  intro c hc l hl
  exact List.mem_range.mpr (literal_lt_variableBound hc hl)

/-- This source is exactly the semantic restriction in the attached foundation. -/
theorem exactThree_columns_iff {f : CNF} (hf : IsExactThreeCNF f) :
    HasColumnSelection (List.range (variableBound f)) f ↔ Satisfiable f := by
  apply column_selection_iff_satisfiable
  · intro c hc
    exact Nat.le_of_eq (hf c hc).1
  · exact variableBound_covers f

/-! ## Scalar row compilation -/

/-- One exactly when this literal has variable `i` and the selected polarity; zero otherwise. -/
def literalEntry (i : Nat) (polarity : Bool) (l : Literal) : Nat :=
  if l.var = i ∧ l.positive = polarity then 1 else 0

/-- The number of occurrences of the indicated signed variable in this clause. -/
def occurrences (i : Nat) (polarity : Bool) (c : Clause) : Nat :=
  total c (literalEntry i polarity)

/-- The base-eight variable-column weight; a one at each occurrence of `i` in `variables`. -/
def variableUnitWeight (variables : List Nat) (i : Nat) : Nat :=
  value 8 (variables.map (fun v => if v = i then 1 else 0))

/-- The scalar weight of one truth-choice row of the digit matrix. -/
def truthWeight (variables : List Nat) (f : CNF) (i : Nat) (polarity : Bool) : Nat :=
  value 8 (f.map (occurrences i polarity)) + 8 ^ f.length * variableUnitWeight variables i

theorem literal_selection_total (yes no : Selection) {variables : List Nat}
    (hnd : variables.Nodup) {l : Literal} (hl : l.var ∈ variables) :
    total variables (fun i => (yes i).toNat * literalEntry i true l +
      (no i).toNat * literalEntry i false l) = (picked yes no l).toNat := by
  have hp (i : Nat) :
      (yes i).toNat * literalEntry i true l + (no i).toNat * literalEntry i false l =
        if i = l.var then (picked yes no l).toNat else 0 := by
    cases hs : l.positive <;> by_cases hi : i = l.var
    all_goals simp [literalEntry, picked, hs, hi, Eq.comm]
  rw [total_congr variables (fun i _ => hp i)]
  exact total_indicator variables l.var (picked yes no l).toNat hnd hl

theorem countSelected_total (yes no : Selection) {variables : List Nat}
    (hnd : variables.Nodup) {c : Clause}
    (hc : ∀ l ∈ c, l.var ∈ variables) :
    countSelected yes no c = total variables (fun i =>
      (yes i).toNat * occurrences i true c + (no i).toNat * occurrences i false c) := by
  induction c with
  | nil => simp [countSelected, occurrences, total_zero, total]
  | cons l c ih =>
      have ht : ∀ k ∈ c, k.var ∈ variables := by
        intro k hk
        exact hc k (by simp [hk])
      have he := literal_selection_total yes no hnd (hc l (by simp))
      have hsplit :
          total variables (fun i =>
            (yes i).toNat * occurrences i true (l :: c) +
              (no i).toNat * occurrences i false (l :: c)) =
          total variables (fun i =>
            (yes i).toNat * literalEntry i true l + (no i).toNat * literalEntry i false l) +
          total variables (fun i =>
            (yes i).toNat * occurrences i true c + (no i).toNat * occurrences i false c) := by
        rw [← total_add]
        apply total_congr
        intro i _
        simp [occurrences, total, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm]
      rw [countSelected, hsplit, he, ih ht]

theorem clause_value_total (yes no : Selection) {variables : List Nat}
    (hnd : variables.Nodup) {f : CNF} (hc : Covers variables f) :
    value 8 (f.map (countSelected yes no)) = total variables (fun i =>
      (yes i).toNat * value 8 (f.map (occurrences i true)) +
        (no i).toNat * value 8 (f.map (occurrences i false))) := by
  have hmap : f.map (countSelected yes no) = f.map (fun c =>
      total variables (fun i => (yes i).toNat * occurrences i true c +
        (no i).toNat * occurrences i false c)) := by
    apply List.map_congr_left
    intro c hc'
    exact countSelected_total yes no hnd (hc c hc')
  rw [hmap, value_map_total]
  apply total_congr
  intro i _
  rw [value_map_add, value_map_mul, value_map_mul]

theorem variable_value_total (yes no : Selection) {variables : List Nat}
    (hnd : variables.Nodup) :
    value 8 (variableDigits yes no variables) = total variables (fun i =>
      ((yes i).toNat + (no i).toNat) * variableUnitWeight variables i) := by
  have hp (v : Nat) (hv : v ∈ variables) :
      total variables (fun i => ((yes i).toNat + (no i).toNat) * (if v = i then 1 else 0)) =
      (yes v).toNat + (no v).toNat := by
    have he (i : Nat) :
        ((yes i).toNat + (no i).toNat) * (if v = i then 1 else 0) =
        if i = v then (yes v).toNat + (no v).toNat else 0 := by
      by_cases h : i = v
      · subst i; simp
      · have h' : v ≠ i := Ne.symm h
        simp [h, h']
    rw [total_congr variables (fun i _ => he i)]
    exact total_indicator variables v ((yes v).toNat + (no v).toNat) hnd hv
  have hm : variableDigits yes no variables = variables.map (fun v =>
      total variables (fun i => ((yes i).toNat + (no i).toNat) * (if v = i then 1 else 0))) := by
    apply List.map_congr_left
    intro v hv
    exact (hp v hv).symm
  rw [hm, value_map_total]
  apply total_congr
  intro i _
  exact value_map_mul 8 variables ((yes i).toNat + (no i).toNat) _

def slackValue (slacks : List Slack) : Nat :=
  value 8 (slacks.map (fun s => s.1.toNat + 2 * s.2.toNat))

theorem clause_value_split (yes no : Selection) {f : CNF} {slacks : List Slack}
    (hlen : slacks.length = f.length) :
    value 8 (clauseDigits yes no f slacks) =
      value 8 (f.map (countSelected yes no)) + slackValue slacks := by
  induction f generalizing slacks with
  | nil =>
      have hs : slacks = [] := List.eq_nil_of_length_eq_zero hlen
      subst slacks
      rfl
  | cons c f ih =>
      cases slacks with
      | nil => simp at hlen
      | cons s ss =>
          have ht : ss.length = f.length := by simpa using hlen
          simp only [clauseDigits, value, List.map_cons]
          rw [ih ht]
          simp [slackValue, value, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm]

/-- Ordinary selected scalar row weights. The two truth rows for each variable
and the two slack rows for each clause are independently optional. -/
def selectedWeight (yes no : Selection) (slacks : List Slack)
    (variables : List Nat) (f : CNF) : Nat :=
  total variables (fun i => (yes i).toNat * truthWeight variables f i true +
    (no i).toNat * truthWeight variables f i false) + slackValue slacks

def HasWeightedSelection (variables : List Nat) (f : CNF) : Prop :=
  ∃ yes no : Selection, ∃ slacks : List Slack,
    slacks.length = f.length ∧ selectedWeight yes no slacks variables f = value 8 (targetDigits variables f)

/-- Transposition of the actual scalar truth/slack rows equals column encoding. -/
theorem selectedWeight_eq_value (yes no : Selection) {variables : List Nat}
    (hnd : variables.Nodup) {f : CNF} (hc : Covers variables f) {slacks : List Slack}
    (hlen : slacks.length = f.length) :
    selectedWeight yes no slacks variables f = value 8 (selectedDigits yes no slacks variables f) := by
  rw [selectedDigits, value_append, clauseDigits_length yes no hlen,
    clause_value_split yes no hlen, clause_value_total yes no hnd hc,
    variable_value_total yes no hnd]
  rw [← total_mul, Nat.add_right_comm _ (slackValue slacks), ← total_add]
  unfold selectedWeight
  congr 1
  apply total_congr
  intro i _
  simp [truthWeight, Nat.mul_add, Nat.add_mul,
    Nat.mul_left_comm, Nat.add_assoc, Nat.add_left_comm]

theorem weighted_selection_iff_satisfiable {variables : List Nat} {f : CNF}
    (hf : IsThreeCNF f) (hnd : variables.Nodup) (hc : Covers variables f) :
    HasWeightedSelection variables f ↔ Satisfiable f := by
  have he : HasWeightedSelection variables f ↔ HasColumnSelection variables f := by
    constructor
    · rintro ⟨yes, no, ss, hlen, hw⟩
      exact ⟨yes, no, ss, hlen, (selectedWeight_eq_value yes no hnd hc hlen).symm.trans hw⟩
    · rintro ⟨yes, no, ss, hlen, hw⟩
      exact ⟨yes, no, ss, hlen, (selectedWeight_eq_value yes no hnd hc hlen).trans hw⟩
  exact he.trans (column_selection_iff_satisfiable hf hc)

/-- The source semantics is the supplied foundation's exact-three-CNF semantics. -/
theorem exactThree_weights_iff {f : CNF} (hf : IsExactThreeCNF f) :
    HasWeightedSelection (List.range (variableBound f)) f ↔ Satisfiable f := by
  apply weighted_selection_iff_satisfiable
  · intro c hc
    exact Nat.le_of_eq (hf c hc).1
  · exact List.nodup_range
  · exact variableBound_covers f

end ConvexUnfolding.SATEncoding
