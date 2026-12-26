import SingleCut.Digits

namespace SingleCut.Weights

open SingleCut.Marked SingleCut.Digits
variable {ι : Type}

theorem count_assignment (vs : List ι) (x : ι → Bool) :
    count (fun l => x l.1 = l.2) (vs.flatMap labels) = vs.length := by
  induction vs with
  | nil => rfl
  | cons i vs ih =>
    cases h : x i <;> simp [count, labels, h] at ih ⊢ <;> omega

theorem labels_cover (vs : List ι) (cover : ∀ i, i ∈ vs) : ∀ l, l ∈ vs.flatMap labels := by
  rintro ⟨i,b⟩
  exact List.mem_flatMap.mpr ⟨i, cover i, by cases b <;> simp [labels]⟩

theorem labels_nodup (vs : List ι) (nd : vs.Nodup) : (vs.flatMap labels).Nodup := by
  induction vs with
  | nil => exact .nil
  | cons i vs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    have absent : ∀ b, (i,b) ∉ vs.flatMap labels := by
      intro b h
      obtain ⟨j, hj, hmem⟩ := List.mem_flatMap.mp h
      have hij : i = j := by
        simp [labels] at hmem
        exact hmem.elim And.left And.left
      exact fresh (hij.symm ▸ hj)
    change ((i,false) :: (i,true) :: vs.flatMap labels).Nodup
    simp [absent, ih nd]

private theorem append_digits (a b : List Nat) (high : Nat) :
    number (a ++ b) high = number a (number b high) := by
  induction a with
  | nil => rfl
  | cons d a ih => simp [number, ih]

noncomputable def rowWeight (rows : CNF ι) (l : Lit ι) : Nat := by
  classical
  exact number (rows.map (count (fun k => k = l))) 1

noncomputable def weight (vs : List ι) (F : CNF ι) (l : Lit ι) : Nat :=
  rowWeight (F ++ vs.map labels) l

variable (P : Lit ι → Prop) [DecidablePred P]

private def selected (ls : List (Lit ι)) (f : Lit ι → Nat) : Nat :=
  (ls.map fun l => if P l then f l else 0).sum

private theorem linear (ls : List (Lit ι)) (f g : Lit ι → Nat) (k : Nat) :
    selected P ls (fun l => f l + k * g l) = selected P ls f + k * selected P ls g := by
  induction ls with
  | nil => simp [selected]
  | cons l ls ih =>
    simp only [selected, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Nat.mul_add]
    by_cases hl : P l <;> simp only [hl, ↓reduceIte, Nat.mul_zero] <;> omega

private theorem ones (ls : List (Lit ι)) : selected P ls (fun _ => 1) = count P ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    by_cases hl : P l <;> simp [selected, count, hl] at ih ⊢ <;> omega

private theorem zero_sum (ls : List (Lit ι)) : (ls.map (fun _ => 0 : Lit ι → Nat)).sum = 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [ih]

open scoped Classical in
private theorem hit (ls : List (Lit ι)) (u : Lit ι) (mem : u ∈ ls) (nd : ls.Nodup) :
    selected P ls (fun l => if u = l then 1 else 0) = if P u then 1 else 0 := by
  induction ls with
  | nil => simp at mem
  | cons l ls ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    simp only [selected, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp mem with rfl | h
    · have z : (ls.map (fun k => if P k then if u = k then 1 else 0 else 0)) =
          ls.map (fun _ => 0) := by
        apply List.map_congr_left
        intro k hk
        have ne : u ≠ k := by rintro rfl; exact fresh hk
        simp [ne]
      rw [z, zero_sum]
      simp
    · have ne : u ≠ l := by rintro rfl; exact fresh h
      rw [ih h tail]
      simp [ne]

open scoped Classical in
private theorem column_count (ls : List (Lit ι))
    (cover : ∀ l, l ∈ ls) (nd : ls.Nodup) (C : Clause ι) :
    selected P ls (fun l => count (fun k => k = l) C) = count P C := by
  induction C with
  | nil => simp [selected, count, zero_sum]
  | cons u C ih =>
    have f : (fun l => count (fun k => k = l) (u :: C)) =
        (fun l => (if u = l then 1 else 0) + 1 * count (fun k => k = l) C) := by
      funext l
      by_cases hl : u = l <;> simp [count, hl, Nat.add_comm]
    rw [f, linear, ih, hit P ls u (cover u) nd]
    by_cases hu : P u <;> simp [count, hu, Nat.add_comm]

private theorem transpose (ls : List (Lit ι))
    (cover : ∀ l, l ∈ ls) (nd : ls.Nodup) (rows : CNF ι) :
    selected P ls (rowWeight rows) = number (rows.map (count P)) (count P ls) := by
  classical
  induction rows with
  | nil => exact ones P ls
  | cons C rows ih =>
    have f : rowWeight (C :: rows) =
        (fun l => count (fun k => k = l) C + 16 * rowWeight rows l) := rfl
    rw [f, linear, ih, column_count P ls cover nd]
    rfl

private theorem slack_sum (F : CNF ι) (s : List Nat) (hs : Slack F s) (high : Nat) :
    number (F.map (count P)) high + number s 0 = clauseValue F P s high := by
  induction hs with
  | nil => exact Nat.add_zero _
  | @cons C s F ss _ _ ih =>
    change (count P C + 16 * number (F.map (count P)) high) + (s + 16 * number ss 0) =
      (count P C + s) + 16 * clauseValue F P ss high
    omega

theorem decompose (ls : List (Lit ι)) (vs : List ι) (F : CNF ι)
    (P : Lit ι → Prop) [DecidablePred P] (slack : List Nat)
    (cover : ∀ l, l ∈ ls) (nd : ls.Nodup) (hs : Slack F slack) :
    (ls.map fun l => if P l then weight vs F l else 0).sum + number slack 0 =
      value vs F P slack (count P ls) := by
  change selected P ls (rowWeight (F ++ vs.map labels)) + number slack 0 = _
  rw [transpose P ls cover nd, List.map_append, append_digits, slack_sum P F slack hs]
  simp [value, variableValue, List.map_map, Function.comp_def]

private theorem lower_bound (rows : CNF ι) (l : Lit ι) :
    16 ^ rows.length ≤ rowWeight rows l := by
  classical
  induction rows with
  | nil => exact Nat.le_refl _
  | cons C rows ih =>
    change 16 ^ (rows.length + 1) ≤ count (fun k => k = l) C + 16 * rowWeight rows l
    rw [Nat.pow_succ]
    omega

theorem slack_lt_weight (vs : List ι) (F : CNF ι)
    (width : ∀ C ∈ F, C.length ≤ 5) (l : Lit ι) :
    number (F.map (fun C => C.length - 1)) 0 < weight vs F l := by
  have low : number (F.map (fun C => C.length - 1)) 0 < 16 ^ F.length := by
    induction F with
    | nil => exact Nat.zero_lt_one
    | cons C F ih =>
      have wc := width C (by simp)
      specialize ih (fun D h => width D (by simp [h]))
      rw [List.length_cons, Nat.pow_succ, List.map_cons, number]
      omega
  have le : 16 ^ F.length ≤ 16 ^ (F ++ vs.map labels).length :=
    Nat.pow_le_pow_right (by decide) (by simp)
  exact Nat.lt_of_lt_of_le low (Nat.le_trans le (lower_bound _ l))

end SingleCut.Weights
