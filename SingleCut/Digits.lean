import SingleCut.Marked

namespace SingleCut.Digits

open SingleCut.Marked

variable {ι : Type}

def number : List Nat → Nat → Nat
  | [], high => high
  | d :: ds, high => d + 16 * number ds high

theorem peel {a b high targetHigh : Nat} (ha : a < 16) (hb : b < 16)
    (eq : a + 16 * high = b + 16 * targetHigh) :
    a = b ∧ high = targetHigh := by omega

inductive Slack : CNF ι → List Nat → Prop
  | nil : Slack [] []
  | cons {C : Clause ι} {s : Nat} {F : CNF ι} {ss : List Nat} :
      s < C.length → Slack F ss → Slack (C :: F) (s :: ss)

def count (P : Lit ι → Prop) [DecidablePred P] (C : Clause ι) : Nat :=
  (C.filter fun l => decide (P l)).length

def labels (i : ι) : Clause ι := [(i, false), (i, true)]

def variableValue (vs : List ι) (P : Lit ι → Prop) [DecidablePred P] (high : Nat) :=
  number (vs.map fun i => count P (labels i)) high

def variableTarget (vs : List ι) (high : Nat) :=
  number (vs.map fun _ => 1) high

def clauseValue (F : CNF ι) (P : Lit ι → Prop) [DecidablePred P]
    (slack : List Nat) (high : Nat) :=
  number (List.zipWith (fun C s => count P C + s) F slack) high

def clauseTarget (F : CNF ι) (high : Nat) :=
  number (F.map List.length) high

def value (vs : List ι) (F : CNF ι) (P : Lit ι → Prop) [DecidablePred P]
    (slack : List Nat) (high : Nat) : Nat :=
  clauseValue F P slack (variableValue vs P high)

def target (vs : List ι) (F : CNF ι) (high : Nat) : Nat :=
  clauseTarget F (variableTarget vs high)

def slackFor (P : Lit ι → Prop) [DecidablePred P] (F : CNF ι) : List Nat :=
  F.map fun C => C.length - count P C

variable (P : Lit ι → Prop) [DecidablePred P]

theorem count_le (C : Clause ι) : count P C ≤ C.length :=
  List.length_filter_le _ _

theorem count_pos (C : Clause ι) : 0 < count P C ↔ ∃ l ∈ C, P l := by
  simp [count, List.length_pos_iff_exists_mem]

def read (i : ι) : Bool := decide (P (i, true))

theorem label_iff (i : ι) :
    count P (labels i) = 1 ↔ ∀ b, P (i, b) ↔ read P i = b := by
  by_cases h0 : P (i, false) <;> by_cases h1 : P (i, true) <;>
    simp [count, labels, read, h0, h1, Bool.forall_bool]

theorem variable_decode (vs : List ι) (high targetHigh : Nat)
    (eq : variableValue vs P high = variableTarget vs targetHigh) :
    high = targetHigh ∧ ∀ i ∈ vs, ∀ b, P (i, b) ↔ read P i = b := by
  induction vs with
  | nil => exact ⟨eq, by simp⟩
  | cons i vs ih =>
    have bound : count P (labels i) ≤ 2 := count_le P _
    change count P (labels i) + 16 * variableValue vs P high =
      1 + 16 * variableTarget vs targetHigh at eq
    obtain ⟨one, rest⟩ := peel (by omega) (by omega) eq
    obtain ⟨same, tail⟩ := ih rest
    refine ⟨same, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact (label_iff P _).mp one
    · exact tail _ h

theorem clause_decode (F : CNF ι) (slack : List Nat) (high targetHigh : Nat)
    (width : ∀ C ∈ F, C.length ≤ 5) (hs : Slack F slack)
    (eq : clauseValue F P slack high = clauseTarget F targetHigh) :
    high = targetHigh ∧ slack = slackFor P F ∧ ∀ C ∈ F, ∃ l ∈ C, P l := by
  induction hs with
  | nil => exact ⟨eq, rfl, by simp⟩
  | @cons C s F ss hs _ ih =>
    have wc := width C (by simp)
    have nc := count_le P C
    change (count P C + s) + 16 * clauseValue F P ss high =
      C.length + 16 * clauseTarget F targetHigh at eq
    obtain ⟨full, rest⟩ := peel (by omega) (by omega) eq
    obtain ⟨same, slackEq, tail⟩ := ih (fun D hD => width D (by simp [hD])) rest
    refine ⟨same, ?_, ?_⟩
    · change s :: ss = (C.length - count P C) :: slackFor P F
      rw [slackEq, show s = C.length - count P C by omega]
    · intro D hD
      rcases List.mem_cons.mp hD with rfl | h
      · apply (count_pos P _).mp
        omega
      · exact tail _ h

theorem decode (vs : List ι) (F : CNF ι) (P : Lit ι → Prop) [DecidablePred P]
    (slack : List Nat) (high targetHigh : Nat)
    (cover : ∀ i, i ∈ vs) (width : ∀ C ∈ F, C.length ≤ 5) (hs : Slack F slack)
    (eq : value vs F P slack high = target vs F targetHigh) :
    ∃ x, models F x ∧ ∀ i b, P (i, b) ↔ x i = b := by
  obtain ⟨vars, _, clauses⟩ :=
    clause_decode P F slack (variableValue vs P high) (variableTarget vs targetHigh) width hs eq
  obtain ⟨_, labelsEq⟩ := variable_decode P vs high targetHigh vars
  refine ⟨read P, ?_, fun i => labelsEq i (cover i)⟩
  intro C hC
  obtain ⟨⟨i,b⟩, mem, selected⟩ := clauses C hC
  exact ⟨(i,b), mem, (labelsEq i (cover i) b).mp selected⟩

theorem encode (vs : List ι) (F : CNF ι) (high : Nat) (x : ι → Bool)
    (hx : models F x) (choice : ∀ i b, P (i, b) ↔ x i = b) :
    Slack F (slackFor P F) ∧ value vs F P (slackFor P F) high = target vs F high := by
  have hvar : variableValue vs P high = variableTarget vs high := by
    have label : ∀ i, count P (labels i) = 1 := by
      intro i
      cases h : x i <;> simp [labels, count, choice, h]
    simp [variableValue, variableTarget, label]
  induction F with
  | nil => exact ⟨.nil, hvar⟩
  | cons C F ih =>
    obtain ⟨head, tail⟩ := (models_cons C F x).mp hx
    obtain ⟨ihs, iheq⟩ := ih tail
    have pos : 0 < count P C := by
      obtain ⟨⟨i, b⟩, mem, h⟩ := head
      exact (count_pos P C).mpr ⟨(i,b), mem, (choice i b).mpr h⟩
    have nc := count_le P C
    have hbound : C.length - count P C < C.length := by omega
    refine ⟨.cons hbound ihs, ?_⟩
    change count P C + (C.length - count P C) + 16 * value vs F P (slackFor P F) high =
      C.length + 16 * target vs F high
    omega

theorem feasible_iff (vs : List ι) (F : CNF ι) (high targetHigh : Nat)
    (cover : ∀ i, i ∈ vs) (width : ∀ C ∈ F, C.length ≤ 5) :
    (∃ slack, Slack F slack ∧ value vs F P slack high = target vs F targetHigh) ↔
    high = targetHigh ∧ ∃ x, models F x ∧ ∀ i b, P (i,b) ↔ x i = b := by
  constructor
  · rintro ⟨s, hs, eq⟩
    have clauses := (clause_decode P F s (variableValue vs P high)
      (variableTarget vs targetHigh) width hs eq).1
    exact ⟨(variable_decode P vs high targetHigh clauses).1,
      decode vs F P s high targetHigh cover width hs eq⟩
  · rintro ⟨rfl, x, hx, choice⟩
    exact ⟨slackFor P F, encode P vs F high x hx choice⟩

def fits (vs : List ι) (F : CNF ι) (high : Nat) (x : ι → Bool) : Prop :=
  ∃ s, Slack F s ∧ value vs F (fun l => x l.1 = l.2) s high = target vs F high

theorem fits_models (vs : List ι) (F : CNF ι) (high : Nat)
    (cover : ∀ i, i ∈ vs) (width : ∀ C ∈ F, C.length ≤ 5) :
    fits vs F high = models F := by
  funext x
  apply propext
  rw [fits, feasible_iff _ _ _ _ _ cover width]
  constructor
  · rintro ⟨_, y, h, eq⟩
    have same : y = x := funext fun i => (eq i (x i)).mp rfl
    exact same ▸ h
  · exact fun h => ⟨rfl, x, h, fun _ _ => Iff.rfl⟩

theorem ncl_digits_iff (G : List (Node ι)) (e : ι) (x : ι → Bool)
    (hx : valid G x) (vs : List (Sum ι Bool)) (cover : ∀ i, i ∈ vs) (high : Nat) :
    Reach (Flip (fits vs (gate (formula G) (e, !(x e))) high))
      (pack x false false) (pack x true true) ↔
    ∃ y, Reach (Flip (valid G)) x y ∧ y e ≠ x e := by
  rw [fits_models _ _ _ cover (fun C h =>
    Nat.le_trans (width_bound G _ C h) (by decide))]
  exact ncl_iff G e x hx

end SingleCut.Digits
