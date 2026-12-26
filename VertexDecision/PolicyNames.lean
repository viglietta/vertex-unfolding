import VertexDecision.PolicyPrune

namespace VertexDecision.PolicyPrint.Compact
open ETR

variable {n m : ℕ}

def termNames : Term (Fin n) → Finset (Fin n)
  | .var i => {i}
  | .int _ => ∅
  | .add a b | .sub a b | .mul a b => termNames a ∪ termNames b

def names : Formula (Fin n) → Finset (Fin n)
  | .const _ => ∅
  | .lt a b | .le a b | .eq a b => termNames a ∪ termNames b
  | .and a b | .or a b => names a ∪ names b

theorem congr_term (x : Term (Fin n)) (w y : Fin n → ℝ)
    (agree : ∀ i ∈ termNames x, w i = y i) : x.eval w = x.eval y := by
  induction x with
  | var i => exact agree i (Finset.mem_singleton_self _)
  | int z => rfl
  | add a b i j | sub a b i j | mul a b i j =>
    have l := i fun k h => agree k (Finset.mem_union.mpr (.inl h))
    have r := j fun k h => agree k (Finset.mem_union.mpr (.inr h))
    simp only [Term.eval,l,r]

theorem congr_formula (x : Formula (Fin n)) (w y : Fin n → ℝ)
    (agree : ∀ i ∈ names x, w i = y i) : x.eval w ↔ x.eval y := by
  induction x with
  | const _ => rfl
  | eq a b | lt a b | le a b =>
    have l := congr_term a w y fun k h => agree k (Finset.mem_union.mpr (.inl h))
    have r := congr_term b w y fun k h => agree k (Finset.mem_union.mpr (.inr h))
    simp only [Formula.eval,l,r]
  | and a b i j | or a b i j =>
    have l := i fun k h => agree k (Finset.mem_union.mpr (.inl h))
    have r := j fun k h => agree k (Finset.mem_union.mpr (.inr h))
    simp only [Formula.eval,l,r]

def count (s : Finset (Fin n)) := max s.card (min 1 n)

theorem count_le (s : Finset (Fin n)) : count s ≤ n := by
  have e := Finset.card_le_univ s
  rw [Fintype.card_fin] at e
  exact max_le e (min_le_right _ _)

def before (s : Finset (Fin n)) (i : Fin n) := s.filter (fun j => j < i)

theorem below (s : Finset (Fin n)) (i : Fin n) (h : i ∈ s) : (before s i).card < s.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _,fun e => ?_⟩
  exact lt_irrefl _ (Finset.mem_filter.mp (e h)).2

def dense (s : Finset (Fin n)) (i : Fin n) : Fin (count s) :=
  if h : i ∈ s then ⟨(before s i).card,(below s i h).trans_le (le_max_left _ _)⟩
  else ⟨0,lt_of_lt_of_le (lt_min (by decide) (Nat.zero_lt_of_lt i.isLt)) (le_max_right _ _)⟩

theorem dense_le (s : Finset (Fin n)) (i : Fin n) : (dense s i).val ≤ i.val := by
  unfold dense
  split
  · change (before s i).card ≤ i.val
    rw [← Finset.card_range i.val]
    refine Finset.card_le_card_of_injOn Fin.val (fun j h => ?_) Fin.val_injective.injOn
    exact Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  exact Nat.zero_le _

theorem dense_lt (s : Finset (Fin n)) {i j : Fin n} (hi : i ∈ s) (hj : j ∈ s) (lt : i < j) :
    dense s i < dense s j := by
  rw [dense,dite_eq_left hi,dense,dite_eq_left hj]
  change (before s i).card < (before s j).card
  apply Finset.card_lt_card
  constructor
  · intro k hk
    obtain ⟨u,v⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨u,v.trans lt⟩
  intro rev
  have g := rev (show i ∈ before s j from Finset.mem_filter.mpr ⟨hi,lt⟩)
  exact lt_irrefl _ (Finset.mem_filter.mp g).2

theorem dense_inj (s : Finset (Fin n)) {i j : Fin n} (hi : i ∈ s) (hj : j ∈ s)
    (eq : dense s i = dense s j) : i = j := by
  rcases lt_trichotomy i j with a|a|a
  · exact ((dense_lt s hi hj a).ne eq).elim
  · exact a
  exact ((dense_lt s hj hi a).ne eq.symm).elim

theorem dense_iff (x : Formula (Fin n)) :
    (∃ w, (x.mapVars (dense (names x))).eval w) ↔ ∃ y, x.eval y := by
  classical
  constructor
  · rintro ⟨w,h⟩
    exact ⟨_,(x.eval_mapVars _ _).mp h⟩
  rintro ⟨y,h⟩
  let s := names x
  let w (j : Fin (count s)) :=
    if e : ∃ i ∈ s, dense s i = j then y e.choose else 0
  refine ⟨w,(x.eval_mapVars _ _).mpr ((congr_formula x _ y ?_).mpr h)⟩
  intro i hi
  have e : ∃ k ∈ s, dense s k = dense s i := ⟨i,hi,rfl⟩
  change w (dense s i) = y i
  rw [show w (dense s i) = y e.choose from dite_eq_left e]
  exact congrArg y (dense_inj s e.choose_spec.1 hi e.choose_spec.2)

theorem map_term {f : Fin n → Fin m} (h : ∀ i, (f i).val ≤ i.val) (x : Term (Fin n)) :
    (Binary.term (x.mapVars f)).length ≤ (Binary.term x).length := by
  induction x with
  | var i =>
    have e : (f i).val.log2 ≤ i.val.log2 := by
      by_cases q : (f i).val = 0
      · simp [q]
      exact Nat.le_of_lt_succ ((Nat.log2_lt q).mpr ((h i).trans_lt Nat.lt_log2_self))
    simp only [Term.mapVars,Binary.term,List.length_cons,Binary.number_length]
    omega
  | int _ => exact le_rfl
  | add a b i j | sub a b i j | mul a b i j =>
    simp only [Term.mapVars,Binary.term,List.length_append,List.length_cons]
    omega

theorem map_body {f : Fin n → Fin m} (h : ∀ i, (f i).val ≤ i.val) (x : Formula (Fin n)) :
    (Binary.body (x.mapVars f)).length ≤ (Binary.body x).length := by
  induction x with
  | const _ => exact le_rfl
  | lt a b | le a b | eq a b =>
    have i := map_term h a
    have j := map_term h b
    simp only [Formula.mapVars,Binary.body,List.length_append,List.length_cons]
    omega
  | and a b i j | or a b i j =>
    simp only [Formula.mapVars,Binary.body,List.length_append,List.length_cons]
    omega

end VertexDecision.PolicyPrint.Compact
