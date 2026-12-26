module

public import ConvexUnfolding.Nets.Fibers.RupCheck

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A memoizing bitset checker for hinted RUP certificates, with a soundness proof

Imports `ConvexUnfolding.Nets.Fibers.RupCheck` (unchanged) only for
its literal semantics `litTrue`, `clauseSat`, `FalseSet`, `falseSet_insert`.

Data (supplied later as two lookup functions, see `ConvexUnfolding.Nets.Guards.Index`):
* `craw i` : clause `i`, packed with base `2^14`, one digit per literal code (`2v` for `v`,
  `2v+1` for `¬v`; codes are `≥ 2`, so digits are nonzero); `clauseAt craw i` decodes it.
* `hraw i` : the hint steps of lemma `i`, packed with base `2^31`; a step digit is
  `(h+1) + 2^17·c`, `h` the id of the hint clause and `c` the literal code that the step makes
  true (`c = 0`: the step must be a conflict).

Checker. `lemmaOK craw hraw i` starts with `F` = bitset of the codes of clause `i` (assumed
false) and runs the steps: with `C` the bitset of clause `h` (`h < i` is required), a conflict
step needs `C ⊆ F`, a unit step needs `C \ F = {c}` and then adds `c xor 1` to `F`.
`rangeR craw hraw s k` checks the ids `s, …, s+k-1`.

Kernel cost. The functions evaluated by `decide +kernel` are written with `Nat.rec`,
`Bool.casesOn` and the GMP-accelerated `Nat` primitives only. The clause bitset `cbm craw h` is
memoized by the kernel's `whnf` cache: `Nat.rec` turns the computed id into a literal, and the
bitset is computed as an argument of `Nat.add`, so each clause is decoded once per declaration.

Proved here (no hypothesis beyond the stated ones): `lemmaOK_sound`, `rangeR_sound`
(every assignment satisfying all clauses with id `< s` satisfies all clauses with id `< s+k`),
`clauseAt_zero_unsat`. Nothing here is about geometry or about a particular CNF.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.Fib.Rup

/-- Fuel of the clause decoder (longer clauses would be truncated identically everywhere). -/
def cfuel : Nat := 4096
/-- Fuel of the hint loop. -/
def hfuel : Nat := 65536

/-- Decode a packed clause: digits base `2^14`, lowest first, stop at `0`. -/
def decodeC : Nat → Nat → List Nat
  | 0, _ => []
  | f+1, n => if n = 0 then [] else (n % 16384) :: decodeC f (n / 16384)

/-- The clause with id `i`. -/
def clauseAt (craw : Nat → Nat) (i : Nat) : List Nat := decodeC cfuel (craw i)

/-! ## Bitsets of clauses -/

/-- Bitset of a list of literal codes, accumulated into `acc`. -/
def bitsL : List Nat → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => bitsL cs (acc ||| (1 <<< c))

theorem testBit_bitsL : ∀ (l : List Nat) (acc x : Nat),
    (bitsL l acc).testBit x = true ↔ (acc.testBit x = true ∨ x ∈ l)
  | [], acc, x => by simp [bitsL]
  | c :: cs, acc, x => by
    rw [bitsL, testBit_bitsL cs, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    constructor
    · intro h
      rcases h with h | h
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (by simp at h; simp [h])
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · intro h
      rcases h with h | h
      · exact Or.inl (by simp [h])
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr h

/-- Kernel form of `bitsL ∘ decodeC` (digit loop with `Nat.rec`). -/
def cbitsR (fuel : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ acc => acc)
    (fun _ ih n acc =>
      Bool.casesOn (motive := fun _ => Nat) (Nat.beq n (nat_lit 0))
        (ih (Nat.div n (nat_lit 16384)) (Nat.lor acc (Nat.shiftLeft (nat_lit 1) (Nat.mod n (nat_lit 16384)))))
        acc) fuel

theorem cbitsR_eq : ∀ (f n acc : Nat), cbitsR f n acc = bitsL (decodeC f n) acc
  | 0, n, acc => rfl
  | f+1, n, acc => by
    have step : cbitsR (f+1) n acc = Bool.casesOn (motive := fun _ => Nat) (Nat.beq n 0)
        (cbitsR f (n / 16384) (acc ||| (1 <<< (n % 16384)))) acc := rfl
    rw [step]
    by_cases hn : n = 0
    · subst hn; rfl
    · have hb : Nat.beq n 0 = false := by
        cases h : Nat.beq n 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hn
      rw [hb]
      show cbitsR f (n / 16384) (acc ||| (1 <<< (n % 16384))) = _
      rw [cbitsR_eq f]
      simp only [decodeC, hn, ↓reduceIte, bitsL]

/-- Memoized clause bitset (see the module docstring). -/
def cbm (craw : Nat → Nat) (h : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (Nat.add (cbitsR cfuel (craw (nat_lit 0)) (nat_lit 0)) (nat_lit 0))
    (fun k _ => Nat.add (cbitsR cfuel (craw (Nat.succ k)) (nat_lit 0)) (nat_lit 0)) h

theorem cbm_eq (craw : Nat → Nat) (h : Nat) : cbm craw h = bitsL (clauseAt craw h) 0 := by
  rw [clauseAt, ← cbitsR_eq]
  cases h with
  | zero => exact Nat.add_zero _
  | succ k => exact Nat.add_zero _

/-! ## Literal negation by `xor 1` -/

theorem litTrue_xor_one (a : Nat → Bool) (c : Nat) : litTrue a (c ^^^ 1) = !litTrue a c := by
  have h1 : (c ^^^ 1) / 2 = c / 2 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_xor]
    have : (1 : Nat).testBit (i+1) = false := by
      rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp
    rw [this]; simp
  have h2 : (c ^^^ 1).testBit 0 = !c.testBit 0 := by
    rw [Nat.testBit_xor]; simp
  rw [Nat.testBit_zero, Nat.testBit_zero] at h2
  unfold litTrue; rw [h1]
  have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
  have hd : (c ^^^ 1) % 2 = 0 ∨ (c ^^^ 1) % 2 = 1 := by omega
  rcases hc with hc | hc <;> rcases hd with hd | hd <;> simp [hc, hd] at h2 ⊢

/-! ## One hint step and the hint loop -/

/-- One hint step: `d = h+1`, `c` the unit literal (`0`: conflict), `k` the continuation. -/
def stepK (craw : Nat → Nat) (id d c F : Nat) (k : Nat → Bool) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) (Nat.blt (Nat.sub d (nat_lit 1)) id) false
    (Bool.casesOn (motive := fun _ => Bool) (Nat.beq c (nat_lit 0))
      (Bool.casesOn (motive := fun _ => Bool)
        (Nat.beq (Nat.xor (cbm craw (Nat.sub d (nat_lit 1)))
            (Nat.land (cbm craw (Nat.sub d (nat_lit 1))) F)) (Nat.shiftLeft (nat_lit 1) c)) false
        (k (Nat.lor F (Nat.shiftLeft (nat_lit 1) (Nat.xor c (nat_lit 1))))))
      (Nat.beq (Nat.land (cbm craw (Nat.sub d (nat_lit 1))) F) (cbm craw (Nat.sub d (nat_lit 1)))))

/-- The hint loop over packed steps `hp`. -/
def hloop (craw : Nat → Nat) (id : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih hp F =>
      Bool.casesOn (motive := fun _ => Bool) (Nat.beq hp (nat_lit 0))
        (stepK craw id (Nat.mod hp (nat_lit 131072)) (Nat.mod (Nat.div hp (nat_lit 131072)) (nat_lit 16384)) F
          (ih (Nat.div hp (nat_lit 2147483648))))
        false)

theorem stepK_spec (craw : Nat → Nat) (id d c F : Nat) (k : Nat → Bool)
    (h : stepK craw id d c F k = true) :
    d - 1 < id ∧ ((c = 0 ∧ cbm craw (d-1) &&& F = cbm craw (d-1)) ∨
      (cbm craw (d-1) ^^^ (cbm craw (d-1) &&& F) = 1 <<< c ∧ k (F ||| (1 <<< (c ^^^ 1))) = true)) := by
  unfold stepK at h
  cases h1 : Nat.blt (d - 1) id
  · rw [show Nat.sub d 1 = d - 1 from rfl, h1] at h; exact absurd h Bool.false_ne_true
  · rw [show Nat.sub d 1 = d - 1 from rfl, h1] at h
    refine ⟨Nat.le_of_ble_eq_true h1, ?_⟩
    cases h2 : Nat.beq c 0
    · rw [h2] at h
      cases h3 : Nat.beq (Nat.xor (cbm craw (d - 1)) (Nat.land (cbm craw (d - 1)) F)) (Nat.shiftLeft 1 c)
      · rw [h3] at h; exact absurd h Bool.false_ne_true
      · rw [h3] at h
        exact Or.inr ⟨Nat.eq_of_beq_eq_true h3, h⟩
    · rw [h2] at h
      exact Or.inl ⟨Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h⟩

theorem hloop_sound (craw : Nat → Nat) (id : Nat) (a : Nat → Bool)
    (hprev : ∀ j, j < id → clauseSat a (clauseAt craw j) = true) :
    ∀ (f hp F : Nat), FalseSet a F → hloop craw id f hp F = true → False
  | 0, hp, F, _, h => by exact absurd h (by simp [hloop])
  | f+1, hp, F, hF, h => by
    have e : hloop craw id (f+1) hp F = Bool.casesOn (motive := fun _ => Bool) (Nat.beq hp 0)
        (stepK craw id (hp % 131072) (hp / 131072 % 16384) F (hloop craw id f (hp / 2147483648)))
        false := rfl
    rw [e] at h
    cases hb : Nat.beq hp 0
    · rw [hb] at h
      obtain ⟨hlt, hcase⟩ := stepK_spec craw id _ _ F _ h
      generalize hpd : hp % 131072 - 1 = j at hlt hcase
      generalize hpc : hp / 131072 % 16384 = c at hcase
      have hsat := hprev j hlt
      rw [cbm_eq] at hcase
      have hmem : ∀ x, x ∈ clauseAt craw j → (bitsL (clauseAt craw j) 0).testBit x = true :=
        fun x hx => (testBit_bitsL _ 0 x).mpr (Or.inr hx)
      obtain ⟨y, hy, hyt⟩ := List.any_eq_true.mp hsat
      rcases hcase with ⟨_, hc⟩ | ⟨hc, hk⟩
      · -- conflict: every literal of the hint clause is in `F`
        have hyF : F.testBit y = true := by
          have := congrArg (fun z => z.testBit y) hc
          simp only [Nat.testBit_and, hmem y hy, Bool.true_and] at this
          exact this
        rw [hF y hyF] at hyt; exact absurd hyt Bool.false_ne_true
      · -- unit step: the only literal outside `F` is `c`
        have hout : ∀ x, x ∈ clauseAt craw j → x ≠ c → F.testBit x = true := by
          intro x hx hne
          have := congrArg (fun z => z.testBit x) hc
          simp only [Nat.testBit_xor, Nat.testBit_and, hmem x hx, Bool.true_and,
            Nat.one_shiftLeft, Nat.testBit_two_pow] at this
          have hne' : decide (c = x) = false := by simp [Ne.symm hne]
          rw [hne'] at this
          cases hFx : F.testBit x
          · rw [hFx] at this; exact absurd this (by decide)
          · rfl
        have hyc : y = c := by
          by_cases hyc : y = c
          · exact hyc
          · rw [hF y (hout y hy hyc)] at hyt; exact absurd hyt Bool.false_ne_true
        subst hyc
        have hneg : litTrue a (y ^^^ 1) = false := by rw [litTrue_xor_one, hyt]; rfl
        exact hloop_sound craw id a hprev f _ _ (falseSet_insert hF _ hneg) hk
    · rw [hb] at h; exact absurd h Bool.false_ne_true

/-! ## Lemmas and ranges -/

/-- Check lemma `id` (hint steps from `hraw id`). -/
def lemmaOK (craw hraw : Nat → Nat) (id : Nat) : Bool := hloop craw id hfuel (hraw id) (cbm craw id)

theorem lemmaOK_sound (craw hraw : Nat → Nat) (id : Nat) (h : lemmaOK craw hraw id = true)
    (a : Nat → Bool) (hprev : ∀ j, j < id → clauseSat a (clauseAt craw j) = true) :
    clauseSat a (clauseAt craw id) = true := by
  cases hs : clauseSat a (clauseAt craw id) with
  | true => rfl
  | false =>
    exfalso
    have hF : FalseSet a (cbm craw id) := by
      intro c hc
      rw [cbm_eq, testBit_bitsL] at hc
      rcases hc with hc | hc
      · simp at hc
      · cases hl : litTrue a c with
        | false => rfl
        | true =>
          have : clauseSat a (clauseAt craw id) = true := List.any_eq_true.mpr ⟨c, hc, hl⟩
          rw [hs] at this; exact absurd this Bool.false_ne_true
    exact hloop_sound craw id a hprev _ _ _ hF h

/-- Check the lemmas `s, …, s+k-1`. -/
def rangeR (craw hraw : Nat → Nat) (s k : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih id => Bool.casesOn (motive := fun _ => Bool) (lemmaOK craw hraw id) false
      (ih (Nat.add id (nat_lit 1)))) k s

theorem rangeR_sound (craw hraw : Nat → Nat) (a : Nat → Bool) :
    ∀ (k s : Nat), rangeR craw hraw s k = true →
    (∀ j, j < s → clauseSat a (clauseAt craw j) = true) →
    ∀ j, j < s + k → clauseSat a (clauseAt craw j) = true
  | 0, s, _, hp => fun j hj => hp j (by omega)
  | k+1, s, h, hp => by
    have e : rangeR craw hraw s (k+1) = Bool.casesOn (motive := fun _ => Bool)
        (lemmaOK craw hraw s) false (rangeR craw hraw (s+1) k) := rfl
    rw [e] at h
    cases hl : lemmaOK craw hraw s
    · rw [hl] at h; exact absurd h Bool.false_ne_true
    · rw [hl] at h
      have hs := lemmaOK_sound craw hraw s hl a hp
      have hp' : ∀ j, j < s + 1 → clauseSat a (clauseAt craw j) = true := by
        intro j hj
        by_cases hj' : j < s
        · exact hp j hj'
        · have : j = s := by omega
          subst this; exact hs
      intro j hj
      exact rangeR_sound craw hraw a k (s+1) h hp' j (by omega)

theorem rangeR_append (craw hraw : Nat → Nat) : ∀ (k1 s k2 : Nat),
    rangeR craw hraw s k1 = true → rangeR craw hraw (s + k1) k2 = true →
    rangeR craw hraw s (k1 + k2) = true
  | 0, s, k2, _, h2 => by simpa using h2
  | k1+1, s, k2, h1, h2 => by
    have e : ∀ s k, rangeR craw hraw s (k+1) = Bool.casesOn (motive := fun _ => Bool)
        (lemmaOK craw hraw s) false (rangeR craw hraw (s+1) k) := fun _ _ => rfl
    rw [e] at h1
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega, e]
    cases hl : lemmaOK craw hraw s
    · rw [hl] at h1; exact absurd h1 Bool.false_ne_true
    · rw [hl] at h1
      show rangeR craw hraw (s+1) (k1 + k2) = true
      exact rangeR_append craw hraw k1 (s+1) k2 h1 (by rw [show s + 1 + k1 = s + (k1 + 1) by omega]; exact h2)

/-! ## Data blocks -/

/-- Entry `j` of a data block `(w, offs, data)`: digit width `w` bits, `offs` the 16-bit start
positions (in digits) of the entries. Only used to define the lookup functions; no property of
it is used in any proof. -/
def ent (b : Nat × Nat × Nat) (j : Nat) : Nat :=
  Nat.mod (Nat.shiftRight b.2.2 (Nat.mul b.1 (Nat.mod (Nat.shiftRight b.2.1 (Nat.mul (nat_lit 16) j)) (nat_lit 65536))))
    (Nat.shiftLeft (nat_lit 1) (Nat.mul b.1 (Nat.sub
      (Nat.mod (Nat.shiftRight b.2.1 (Nat.mul (nat_lit 16) (Nat.add j (nat_lit 1)))) (nat_lit 65536))
      (Nat.mod (Nat.shiftRight b.2.1 (Nat.mul (nat_lit 16) j)) (nat_lit 65536)))))

/-- A clause whose packed form is `0` is the empty clause, hence false. -/
theorem clauseAt_zero_unsat (craw : Nat → Nat) (i : Nat) (h : craw i = 0) (a : Nat → Bool) :
    clauseSat a (clauseAt craw i) = false := by
  rw [clauseAt, h]; rfl

/-- Chaining: if all clauses below `M` are satisfied, the ranges `[M, e)` were checked, and clause
`e-1` is empty, then no assignment satisfies all clauses below `M`. -/
theorem unsat_of_range (craw hraw : Nat → Nat) (M k : Nat) (hr : rangeR craw hraw M k = true)
    (hk : 0 < k) (he : craw (M + k - 1) = 0) (a : Nat → Bool) :
    ∃ j, j < M ∧ clauseSat a (clauseAt craw j) = false := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ j, j < M → clauseSat a (clauseAt craw j) = true := by
    intro j hj
    cases hs : clauseSat a (clauseAt craw j)
    · exact absurd ⟨j, hj, hs⟩ hno
    · rfl
  have := rangeR_sound craw hraw a k M hr hall (M + k - 1) (by omega)
  rw [clauseAt_zero_unsat craw _ he a] at this
  exact Bool.false_ne_true this

end ConvexUnfolding.SectionI.H1Cert
