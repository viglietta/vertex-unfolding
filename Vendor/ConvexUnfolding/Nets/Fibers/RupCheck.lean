module

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A kernel-cheap clausal-proof checker (hinted RUP / LRAT-style) with a soundness proof

Core Lean only, no imports.

Purpose: a checked format for the guard-obstruction refutation (H1, Lemma H1.1 of
the design notes) whose
kernel replay is cheap. Clauses and hint lists are stored as *packed natural numbers*
inside a few large `Nat` literals ("blocks"), so that the kernel works almost only with its
GMP-accelerated `Nat` operations (`>>>`, `%`, `/`, `|||`, `testBit`); the set of literals
falsified so far is a bitset `F : Nat`.

Encoding.
* A literal code is `2v` (variable `v` true) or `2v+1` (variable `v` false); `litTrue a c`.
* A packed list with digit width `w` is `∑ (x_k+1)·2^(w k)` (digits nonzero); `unpack`.
* A block is a pair `(offs, data)`: `offs` holds `BS+1` start positions (24-bit fields) and
  `data` the digits; `dbRaw w db i` extracts entry `i` of the block list `db`.
* `clauseAt cdb i := unpack LB fuel (dbRaw 14 cdb i)`, `hintsAt hdb i := unpack HB fuel (dbRaw 17 hdb i)`.

Checker. `lemmaOK cdb id hp` starts from `F` = bitset of the literals of clause `id`
(assumed false) and processes the hints (ids `< id`) in order: a hint clause with no literal
outside `F` closes the check; a hint clause with exactly one literal `l` outside `F` adds the
complement of `l` to `F`; anything else fails. `rangeOK cdb hdb id k` checks ids `id .. id+k-1`.

Proved here (no hypothesis beyond the stated ones):
* `lemmaOK_sound`: if every clause with id `< id` is satisfied by `a` and `lemmaOK` accepts,
  clause `id` is satisfied by `a`;
* `rangeOK_sound`: the same for a whole range;
* `dbRaw_append`: lookups are stable under appending blocks (used to chain modules);
* `clauseAt_zero`: the packed empty clause is unsatisfiable.

Nothing here is about geometry; nothing is assumed about the data. Correctness of a
particular certificate is established only by a kernel evaluation of `rangeOK` (see the
chunk modules `ConvexUnfolding.Nets.Fibers.GuardRup*`).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.Rup

/-- Digit base of packed clauses (`2^14`). -/
def LB : Nat := 16384
/-- Digit base of packed hint lists (`2^17`). -/
def HB : Nat := 131072
/-- Entries per block. -/
def BS : Nat := 2048
/-- Fuel of every packed-list loop (longer lists are truncated identically everywhere). -/
def fuel : Nat := 1024

/-- Truth value of literal code `c` under the assignment `a`. -/
def litTrue (a : Nat → Bool) (c : Nat) : Bool := a (c / 2) == (c % 2 == 0)

/-- The complementary literal code. -/
def neg (c : Nat) : Nat := if c % 2 = 0 then c + 1 else c - 1

theorem litTrue_neg (a : Nat → Bool) (c : Nat) : litTrue a (neg c) = !litTrue a c := by
  unfold litTrue neg
  by_cases h : c % 2 = 0
  · simp only [h, ↓reduceIte]
    have h1 : (c+1)/2 = c/2 := by omega
    have h2 : (c+1) % 2 = 1 := by omega
    rw [h1, h2]; cases a (c/2) <;> rfl
  · simp only [h, ↓reduceIte]
    have h1 : (c-1)/2 = c/2 := by omega
    have h2 : (c-1) % 2 = 0 := by omega
    have h3 : c % 2 = 1 := by omega
    rw [h1, h2, h3]; cases a (c/2) <;> rfl

/-- A clause (list of literal codes) is satisfied. -/
def clauseSat (a : Nat → Bool) (cl : List Nat) : Bool := cl.any (litTrue a)

/-- Decode a packed list with digit base `B`. -/
def unpack (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f+1, n => if n = 0 then [] else (n % B - 1) :: unpack B f (n / B)

/-! ## Unit scan -/

/-- Result of scanning a clause against a false-set. -/
inductive Res where
  | none
  | one (l : Nat)
  | many

/-- List form of the scan. -/
def scanL (F : Nat) : List Nat → Res → Res
  | [], r => r
  | c :: cs, r =>
    if F.testBit c then scanL F cs r else
    match r with
    | .none => scanL F cs (.one c)
    | _ => .many

/-- Packed form of the scan (what the kernel runs). -/
def scanP (F : Nat) : Nat → Nat → Res → Res
  | 0, _, r => r
  | f+1, n, r =>
    if n = 0 then r else
    if F.testBit (n % LB - 1) then scanP F f (n / LB) r else
    match r with
    | .none => scanP F f (n / LB) (.one (n % LB - 1))
    | _ => .many

theorem scanP_eq (F : Nat) : ∀ (f n : Nat) (r : Res), scanP F f n r = scanL F (unpack LB f n) r
  | 0, n, r => by simp [scanP, unpack, scanL]
  | f+1, n, r => by
    unfold scanP unpack
    by_cases hn : n = 0
    · simp [hn, scanL]
    · simp only [hn, ↓reduceIte, scanL]
      by_cases ht : F.testBit (n % LB - 1) = true
      · simp only [ht, ↓reduceIte]; exact scanP_eq F f _ r
      · simp only [ht]
        cases r with
        | none => exact scanP_eq F f _ _
        | one l => rfl
        | many => rfl

/-- The literals of `F` are all false under `a`. -/
def FalseSet (a : Nat → Bool) (F : Nat) : Prop := ∀ c, F.testBit c = true → litTrue a c = false

theorem scanL_none (F : Nat) : ∀ (cl : List Nat) (r : Res), scanL F cl r = .none →
    ∀ c, c ∈ cl → F.testBit c = true
  | [], _, _ => by simp
  | c :: cs, r, h => by
    intro x hx
    unfold scanL at h
    by_cases ht : F.testBit c = true
    · simp only [ht, ↓reduceIte] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ht
      · exact scanL_none F cs r h x hx'
    · simp only [ht] at h
      cases r with
      | none =>
        -- scanL from `.one c` can never return `.none`
        exfalso
        have : ∀ (ds : List Nat) (l : Nat), scanL F ds (.one l) ≠ .none := by
          intro ds
          induction ds with
          | nil => intro l; simp [scanL]
          | cons d ds ih =>
            intro l; unfold scanL
            by_cases hd : F.testBit d = true
            · simp only [hd, ↓reduceIte]; exact ih l
            · simp only [hd]; simp
        exact this cs c h
      | one l => simp at h
      | many => simp at h

theorem scanL_one (F : Nat) : ∀ (cl : List Nat) (r : Res) (l : Nat), scanL F cl r = .one l →
    (r = .none ∨ r = .one l) ∧ ∀ c, c ∈ cl → F.testBit c = true ∨ c = l
  | [], r, l, h => by
    simp only [scanL] at h; subst h; simp
  | c :: cs, r, l, h => by
    unfold scanL at h
    by_cases ht : F.testBit c = true
    · simp only [ht, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := scanL_one F cs r l h
      refine ⟨h1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl ht
      · exact h2 x hx'
    · simp only [ht] at h
      cases r with
      | none =>
        obtain ⟨h1, h2⟩ := scanL_one F cs (.one c) l h
        have hcl : c = l := by
          rcases h1 with h1 | h1
          · simp at h1
          · simpa using h1
        refine ⟨Or.inl rfl, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr hcl
        · exact h2 x hx'
      | one _ => simp at h
      | many => simp at h

theorem falseSet_insert {a : Nat → Bool} {F : Nat} (hF : FalseSet a F) (l : Nat)
    (hl : litTrue a l = false) : FalseSet a (F ||| (1 <<< l)) := by
  intro c hc
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow] at hc
  rcases Bool.or_eq_true_iff.mp hc with h | h
  · exact hF c h
  · have : l = c := by simpa using h
    subst this; exact hl

/-! ## Hint processing -/

/-- List form of the hint loop. -/
def hintsL (cl : Nat → List Nat) (id F : Nat) : List Nat → Bool
  | [] => false
  | h :: hs =>
    if h < id then
      match scanL F (cl h) .none with
      | .none => true
      | .one l => hintsL cl id (F ||| (1 <<< neg l)) hs
      | .many => false
    else false

theorem hintsL_sound (cl : Nat → List Nat) (id : Nat) (a : Nat → Bool)
    (hprev : ∀ j, j < id → clauseSat a (cl j) = true) :
    ∀ (hs : List Nat) (F : Nat), FalseSet a F → hintsL cl id F hs = true → False
  | [], F, _, h => by simp [hintsL] at h
  | h :: hs, F, hF, hc => by
    unfold hintsL at hc
    by_cases hlt : h < id
    · simp only [hlt, ↓reduceIte] at hc
      have hsat := hprev h hlt
      cases hs0 : scanL F (cl h) .none with
      | none =>
        have hall := scanL_none F (cl h) .none hs0
        unfold clauseSat at hsat
        obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp hsat
        rw [hF c (hall c hc1)] at hc2
        exact Bool.false_ne_true hc2
      | one l =>
        rw [hs0] at hc
        obtain ⟨_, hall⟩ := scanL_one F (cl h) .none l hs0
        have hl : litTrue a l = true := by
          unfold clauseSat at hsat
          obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp hsat
          rcases hall c hc1 with h1 | h1
          · rw [hF c h1] at hc2; exact absurd hc2 Bool.false_ne_true
          · subst h1; exact hc2
        have hn : litTrue a (neg l) = false := by rw [litTrue_neg, hl]; rfl
        exact hintsL_sound cl id a hprev hs _ (falseSet_insert hF _ hn) hc
      | many => rw [hs0] at hc; simp at hc
    · simp [hlt] at hc

/-- Packed form of the hint loop. -/
def hintsP (cl : Nat → Nat) (id F : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f+1, hp =>
    if hp = 0 then false else
    if hp % HB - 1 < id then
      match scanP F fuel (cl (hp % HB - 1)) .none with
      | .none => true
      | .one l => hintsP cl id (F ||| (1 <<< neg l)) f (hp / HB)
      | .many => false
    else false

theorem unpack_succ (B f n : Nat) :
    unpack B (f+1) n = if n = 0 then [] else (n % B - 1) :: unpack B f (n / B) := rfl

theorem hintsP_eq (cl : Nat → Nat) (id : Nat) : ∀ (f hp F : Nat),
    hintsP cl id F f hp = hintsL (fun j => unpack LB fuel (cl j)) id F (unpack HB f hp)
  | 0, hp, F => by simp [hintsP, unpack, hintsL]
  | f+1, hp, F => by
    rw [unpack_succ]; unfold hintsP
    by_cases hn : hp = 0
    · simp [hn, hintsL]
    · simp only [hn, ↓reduceIte, hintsL]
      by_cases hlt : hp % HB - 1 < id
      · simp only [hlt, ↓reduceIte, scanP_eq]
        generalize scanL F (unpack LB fuel (cl (hp % HB - 1))) Res.none = r
        cases r with
        | none => rfl
        | one l => exact hintsP_eq cl id f _ _
        | many => rfl
      · simp [hlt]

/-! ## Initial false-set -/

/-- Bitset of a list of literal codes. -/
def mkFL : List Nat → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => mkFL cs (acc ||| (1 <<< c))

/-- Packed form. -/
def mkFP : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | f+1, n, acc => if n = 0 then acc else mkFP f (n / LB) (acc ||| (1 <<< (n % LB - 1)))

theorem mkFP_eq : ∀ (f n acc : Nat), mkFP f n acc = mkFL (unpack LB f n) acc
  | 0, n, acc => by simp [mkFP, unpack, mkFL]
  | f+1, n, acc => by
    unfold mkFP unpack
    by_cases hn : n = 0
    · simp [hn, mkFL]
    · simp only [hn, ↓reduceIte, mkFL]; exact mkFP_eq f _ _

theorem mkFL_false (a : Nat → Bool) : ∀ (cl : List Nat) (acc : Nat), FalseSet a acc →
    (∀ c, c ∈ cl → litTrue a c = false) → FalseSet a (mkFL cl acc)
  | [], acc, h, _ => h
  | c :: cs, acc, h, hc => by
    unfold mkFL
    exact mkFL_false a cs _ (falseSet_insert h c (hc c (by simp)))
      (fun x hx => hc x (List.mem_cons_of_mem _ hx))

theorem falseSet_zero (a : Nat → Bool) : FalseSet a 0 := by
  intro c h; simp at h

/-! ## Blocks and lookups -/

/-- Field `i` of width `w` bits. -/
def field (x w i : Nat) : Nat := (x >>> (w * i)) % (1 <<< w)

/-- Entry `j` of a block `(offs, data)` with digit width `w`. -/
def blockRaw (w : Nat) (b : Nat × Nat) (j : Nat) : Nat :=
  (b.2 >>> (w * field b.1 24 j)) % (1 <<< (w * (field b.1 24 (j+1) - field b.1 24 j)))

/-- Entry `i` of a list of blocks. -/
def dbRaw (w : Nat) (db : List (Nat × Nat)) (i : Nat) : Nat :=
  blockRaw w (db.getD (i / BS) (0, 0)) (i % BS)

theorem dbRaw_append (w : Nat) (db more : List (Nat × Nat)) (i : Nat) (h : i / BS < db.length) :
    dbRaw w (db ++ more) i = dbRaw w db i := by
  unfold dbRaw
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- The clause with id `i`. -/
def clauseAt (cdb : List (Nat × Nat)) (i : Nat) : List Nat := unpack LB fuel (dbRaw 14 cdb i)

/-- One lemma: clause `id` with packed hints `hp`. -/
def lemmaOK (cdb : List (Nat × Nat)) (id hp : Nat) : Bool :=
  hintsP (dbRaw 14 cdb) id (mkFP fuel (dbRaw 14 cdb id) 0) fuel hp

theorem lemmaOK_sound (cdb : List (Nat × Nat)) (id hp : Nat) (h : lemmaOK cdb id hp = true)
    (a : Nat → Bool) (hprev : ∀ j, j < id → clauseSat a (clauseAt cdb j) = true) :
    clauseSat a (clauseAt cdb id) = true := by
  cases hs : clauseSat a (clauseAt cdb id) with
  | true => rfl
  | false =>
    exfalso
    have hall : ∀ c, c ∈ clauseAt cdb id → litTrue a c = false := by
      intro c hc
      cases hl : litTrue a c with
      | false => rfl
      | true =>
        have : clauseSat a (clauseAt cdb id) = true := List.any_eq_true.mpr ⟨c, hc, hl⟩
        rw [hs] at this; exact absurd this Bool.false_ne_true
    have hF := mkFL_false a (clauseAt cdb id) 0 (falseSet_zero a) hall
    unfold lemmaOK at h
    rw [hintsP_eq, mkFP_eq] at h
    exact hintsL_sound (fun j => unpack LB fuel (dbRaw 14 cdb j)) id a hprev _ _ hF h

/-- Check the lemmas `id, …, id+k-1`, with hint lists taken from the hint blocks `hdb`. -/
def rangeOK (cdb hdb : List (Nat × Nat)) : Nat → Nat → Bool
  | _, 0 => true
  | id, k+1 => lemmaOK cdb id (dbRaw 17 hdb id) && rangeOK cdb hdb (id+1) k

theorem rangeOK_sound (cdb hdb : List (Nat × Nat)) (a : Nat → Bool) :
    ∀ (k id : Nat), rangeOK cdb hdb id k = true →
    (∀ j, j < id → clauseSat a (clauseAt cdb j) = true) →
    ∀ j, j < id + k → clauseSat a (clauseAt cdb j) = true
  | 0, id, _, hp => fun j hj => hp j (by omega)
  | k+1, id, h, hp => by
    unfold rangeOK at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have hid := lemmaOK_sound cdb id _ h1 a hp
    have hp' : ∀ j, j < id + 1 → clauseSat a (clauseAt cdb j) = true := by
      intro j hj
      by_cases hj' : j < id
      · exact hp j hj'
      · have : j = id := by omega
        subst this; exact hid
    intro j hj
    exact rangeOK_sound cdb hdb a k (id+1) h2 hp' j (by omega)

theorem clauseAt_append (cdb more : List (Nat × Nat)) (i : Nat) (h : i / BS < cdb.length) :
    clauseAt (cdb ++ more) i = clauseAt cdb i := by
  unfold clauseAt; rw [dbRaw_append 14 cdb more i h]

/-- Chaining modules: a range checked against a prefix `cdb` of the final block list
`cdb ++ more` is sound for the final list (all ids `< s + k` lie in the prefix). -/
theorem rangeOK_transfer (cdb more hdb : List (Nat × Nat)) (s k : Nat)
    (h : rangeOK cdb hdb s k = true) (hk : (s + k) ≤ BS * cdb.length) (a : Nat → Bool)
    (hp : ∀ j, j < s → clauseSat a (clauseAt (cdb ++ more) j) = true) :
    ∀ j, j < s + k → clauseSat a (clauseAt (cdb ++ more) j) = true := by
  have hlt : ∀ j, j < s + k → j / BS < cdb.length := by
    intro j hj
    have hBS : 0 < BS := by decide
    exact (Nat.div_lt_iff_lt_mul hBS).mpr (by rw [Nat.mul_comm]; omega)
  have hp' : ∀ j, j < s → clauseSat a (clauseAt cdb j) = true := by
    intro j hj; rw [← clauseAt_append cdb more j (hlt j (by omega))]; exact hp j hj
  intro j hj
  rw [clauseAt_append cdb more j (hlt j hj)]
  exact rangeOK_sound cdb hdb a k s h hp' j hj

/-- A clause whose packed form is `0` is the empty clause. -/
theorem clauseSat_of_raw_zero (cdb : List (Nat × Nat)) (i : Nat) (h : dbRaw 14 cdb i = 0)
    (a : Nat → Bool) : clauseSat a (clauseAt cdb i) = false := by
  unfold clauseAt; rw [h]; simp [fuel, unpack, clauseSat]

end ConvexUnfolding.SectionI.Fib.Rup
