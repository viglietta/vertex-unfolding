module

public import ConvexUnfolding.Development.RationalHeight
public import ConvexUnfolding.Nets.Body.Defs

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Diagonal contact rows, the dyadic-curve expansion and the coefficient height

Module `ConvexUnfolding.Nets.Heights.RowExpansion`,
namespace `ConvexUnfolding.SectionI.HGT`.

Literal Lean ports of three production Python functions
:

* `DiagRow` = Python `DiagonalRow(constant, coefficients)` (the row
  `c + Σ_j a_j R_j^2` in the 136 absolute birth reliefs);
* `expandRow row base d` = Python `expand_row(row, base, d)`: the coefficient list
  (length `2m+1`, `m = base.length`) of `c + Σ_j a_j (R0_j + d t^j)^2` in `t`, with
  `result[0] = c + Σ a_j R0_j^2`, `result[j] += 2 a_j R0_j d`, `result[2j] += a_j d^2`
  (`j = 1..m`, colliding indices added, exactly as the Python list updates);
* `coefHt p` = Python `coefficient_height(p) = max(1, max_c max(bitlen|num c|, bitlen den c))`,
  written with CON's `Con.ratBits` and `Con.maxList`;
* `streamHeight rows base d` = the height fold of Python
  `reduction_pipeline.stream_coefficient_bound` (`height = 1`, then `max` over rows).

Python `expand_row` raises on a length mismatch or an identically zero row; the Lean
port is total (missing coefficients read as `0`) and agrees with Python whenever
Python returns. Python sums `result[0]` left to right, Lean with `foldr`; the
values are equal (exact rational arithmetic).

What is proved: the closed-form height bound `expandRow_height` for a row whose base
reliefs share a common factor `ρ` (`base = rs.map (ρ * ·)`, the production form
`R0_j = ρ_U r_j`), and its consequences `coefHt_expandRow_le` and `streamHeight_le`.
Heights are the inherited `RationalHeight.Height B q` (`|num| ≤ 2^B`, `den ≤ 2^B`);
`ratBits_le_of_height` converts to Python bit lengths.

Nothing here defines the exterior rows themselves (Python `all_exterior_rows`); no
statement about which rows the production pipeline emits is made here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.HGT

open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)

/-! ## 1. Python bit size versus `Height` -/

theorem bitLength_le_of_le_pow {n B : Nat} (h : n≤2^B) : bitLength n≤B+1 := by
  unfold bitLength
  by_cases hn : n=0
  · simp [hn]
  · simp only [hn,↓reduceIte]
    have hlt : n<2^(B+1) := by
      have := Nat.pow_lt_pow_right (a:=2) (by decide) (Nat.lt_succ_self B)
      omega
    have := (Nat.log2_lt hn).mpr hlt
    omega

/-- `Height B q` bounds the Python bit size by `B+1`. -/
theorem ratBits_le_of_height {B : Nat} {q : Rat} (h : Height B q) : Con.ratBits q≤B+1 := by
  unfold Con.ratBits
  exact Nat.max_le.mpr ⟨bitLength_le_of_le_pow h.1,bitLength_le_of_le_pow h.2⟩

theorem lt_pow_bitLength (n : Nat) : n<2^(bitLength n) := by
  unfold bitLength
  by_cases hn : n=0
  · simp [hn]
  · simp only [hn,↓reduceIte]
    exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)

/-- Every rational has `Height (ratBits q)`. -/
theorem height_ratBits (q : Rat) : Height (Con.ratBits q) q := by
  unfold Con.ratBits Height
  constructor
  · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (lt_pow_bitLength _)
      (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)))
  · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (lt_pow_bitLength _)
      (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)))

/-! ## 2. Rows, expansion, coefficient height -/

/-- Python `DiagonalRow`: the row `constant + Σ_j coefficients[j] * R_j^2` (data only). -/
structure DiagRow where
  constant : Rat
  coefficients : List Rat

/-- Coefficient `a_{j+1}` (Python index `j`), `0` if absent. -/
def coeffAt (r : DiagRow) (j : Nat) : Rat := r.coefficients.getD j 0

/-- Base relief `R0_{j+1}` (Python index `j`), `0` if absent. -/
def baseAt (base : List Rat) (j : Nat) : Rat := base.getD j 0

/-- Sum of a list of rationals (right fold). -/
def qsum (l : List Rat) : Rat := l.foldr (fun a s => a+s) 0

/-- Python `result[0] = constant + Σ_j a_j*r0_j*r0_j`. -/
def constantTerm (r : DiagRow) (base : List Rat) : Rat :=
  r.constant+qsum ((List.range base.length).map fun j => coeffAt r j*baseAt base j*baseAt base j)

/-- Coefficient of `t^k` in Python `expand_row(row, base, d)`. -/
def expandCoeff (r : DiagRow) (base : List Rat) (d : Rat) (k : Nat) : Rat :=
  (if k=0 then constantTerm r base else 0)+
  (if 1≤k ∧ k≤base.length then 2*coeffAt r (k-1)*baseAt base (k-1)*d else 0)+
  (if k%2=0 ∧ 2≤k ∧ k≤2*base.length then coeffAt r (k/2-1)*d*d else 0)

/-- Python `expand_row(row, base, d)`: the `2m+1` coefficients. -/
def expandRow (r : DiagRow) (base : List Rat) (d : Rat) : List Rat :=
  (List.range (2*base.length+1)).map (expandCoeff r base d)

/-- Python `coefficient_height(polynomial)`. -/
def coefHt (p : List Rat) : Nat := max 1 (Con.maxList (p.map Con.ratBits))

/-- Python `stream_coefficient_bound(...)['coefficient_height']` for a given row stream. -/
def streamHeight (rows : List DiagRow) (base : List Rat) (d : Rat) : Nat :=
  rows.foldl (fun h r => max h (coefHt (expandRow r base d))) 1

/-! ## 3. Height lemmas -/

/-- `Con.maxList` on a cons (by `rfl`; no equation lemma of CON's definition is generated here). -/
theorem maxList_cons (a : Nat) (l : List Nat) : Con.maxList (a::l)=max a (Con.maxList l) := rfl

theorem height_getD {h : Nat} {l : List Rat} (hl : ∀ a, a∈l → Height h a) (j : Nat) :
    Height h (l.getD j 0) := by
  induction l generalizing j with
  | nil => simpa using height_mono height_zero (Nat.zero_le h)
  | cons a t ih =>
    cases j with
    | zero => simpa using hl a (by simp)
    | succ j => simpa using ih (fun b hb => hl b (by simp [hb])) j

theorem getD_map_mul (ρ : Rat) (rs : List Rat) (j : Nat) :
    (rs.map (fun t => ρ*t)).getD j 0=ρ*rs.getD j 0 := by
  induction rs generalizing j with
  | nil => simp
  | cons a t ih =>
    cases j with
    | zero => simp
    | succ j => simpa using ih j

theorem qsum_height {h : Nat} : ∀ l : List Rat, (∀ a, a∈l → Height h a) →
    Height (l.length*(h+1)) (qsum l)
  | [], _ => by simpa [qsum] using height_zero
  | a::t, hl => by
    have ht := qsum_height t (fun b hb => hl b (by simp [hb]))
    have := height_add (hl a (by simp)) ht
    simp only [qsum,List.foldr_cons,List.length_cons] at this ⊢
    exact height_mono this (by rw [Nat.succ_mul]; omega)

theorem qsum_factor (ρ : Rat) (f : Nat → Rat) (g : Nat → Rat) :
    ∀ L : List Nat, qsum (L.map fun j => f j*(ρ*g j)*(ρ*g j))=ρ*ρ*qsum (L.map fun j => f j*g j*g j)
  | [] => by simp [qsum]
  | j::L => by
    have ih := qsum_factor ρ f g L
    simp only [qsum,List.map_cons,List.foldr_cons] at ih ⊢
    rw [ih]
    grind

/-- **Closed-form height of every expanded coefficient.** For a row with
`Height hc constant`, every coefficient of `Height ha`, base reliefs `ρ * t_j`
with `Height ht t_j`, `Height hρ ρ`, and a scale `d` of `Height hd`, every
coefficient of `expand_row` has `Height (max (hc+2hρ+m(ha+2ht+1)+1) (2ha+hρ+ht+3hd+2))`,
`m` the number of base reliefs. -/
theorem expandCoeff_height (r : DiagRow) (ρ d : Rat) (rs : List Rat) {hc ha ht hρ hd : Nat}
    (hcH : Height hc r.constant) (haH : ∀ a, a∈r.coefficients → Height ha a)
    (htH : ∀ t, t∈rs → Height ht t) (hρH : Height hρ ρ) (hdH : Height hd d) (k : Nat) :
    Height (max (hc+2*hρ+rs.length*(ha+2*ht+1)+1) (2*ha+hρ+ht+3*hd+2))
      (expandCoeff r (rs.map fun t => ρ*t) d k) := by
  have hA : ∀ j, Height ha (coeffAt r j) := fun j => height_getD haH j
  have hT : ∀ j, Height ht (rs.getD j 0) := fun j => height_getD htH j
  have hB : ∀ j, baseAt (rs.map fun t => ρ*t) j=ρ*rs.getD j 0 := fun j => getD_map_mul ρ rs j
  have hlen : (rs.map fun t => ρ*t).length=rs.length := List.length_map _
  -- the constant term
  have hC : Height (hc+2*hρ+rs.length*(ha+2*ht+1)+1) (constantTerm r (rs.map fun t => ρ*t)) := by
    unfold constantTerm
    rw [hlen]
    have e : ((List.range rs.length).map fun j => coeffAt r j*baseAt (rs.map fun t => ρ*t) j*
        baseAt (rs.map fun t => ρ*t) j)=((List.range rs.length).map fun j =>
          coeffAt r j*(ρ*rs.getD j 0)*(ρ*rs.getD j 0)) := by
      apply List.map_congr_left
      intro j _
      rw [hB j]
    rw [e,qsum_factor ρ (coeffAt r) (fun j => rs.getD j 0)]
    have hs : Height ((List.range rs.length).length*(ha+2*ht+1))
        (qsum ((List.range rs.length).map fun j => coeffAt r j*rs.getD j 0*rs.getD j 0)) := by
      have := qsum_height (h:=ha+2*ht) ((List.range rs.length).map fun j =>
        coeffAt r j*rs.getD j 0*rs.getD j 0) (by
          intro a ha'
          simp only [List.mem_map] at ha'
          obtain ⟨j,_,rfl⟩ := ha'
          exact height_mono (height_mul (height_mul (hA j) (hT j)) (hT j)) (by omega))
      simpa using this
    rw [List.length_range] at hs
    have hρρ := height_mul hρH hρH
    have := height_add hcH (height_mul hρρ hs)
    exact height_mono this (by omega)
  -- the linear piece and the quadratic piece
  have hL : ∀ j, Height (1+ha+hρ+ht+hd) (2*coeffAt r j*baseAt (rs.map fun t => ρ*t) j*d) := by
    intro j
    rw [hB j]
    exact height_mono (height_mul (height_mul (height_mul height_two (hA j))
      (height_mul hρH (hT j))) hdH) (by omega)
  have hQ : ∀ j, Height (ha+2*hd) (coeffAt r j*d*d) := by
    intro j
    exact height_mono (height_mul (height_mul (hA j) hdH) hdH) (by omega)
  unfold expandCoeff
  by_cases hk : k=0
  · subst hk
    rw [ite_eq_left rfl,ite_eq_right (by omega),ite_eq_right (by omega),Rat.add_zero,Rat.add_zero]
    exact height_mono hC (Nat.le_max_left _ _)
  · simp only [hk,↓reduceIte,Rat.zero_add]
    have hl : Height (1+ha+hρ+ht+hd) (if 1≤k ∧ k≤(rs.map fun t => ρ*t).length then
        2*coeffAt r (k-1)*baseAt (rs.map fun t => ρ*t) (k-1)*d else 0) := by
      split
      · exact hL _
      · exact height_mono height_zero (Nat.zero_le _)
    have hq : Height (ha+2*hd) (if k%2=0 ∧ 2≤k ∧ k≤2*(rs.map fun t => ρ*t).length then
        coeffAt r (k/2-1)*d*d else 0) := by
      split
      · exact hQ _
      · exact height_mono height_zero (Nat.zero_le _)
    exact height_mono (height_add hl hq) (by omega)

/-- Python `coefficient_height(expand_row(row, ρ·rs, d))` is at most the closed form plus one. -/
theorem coefHt_expandRow_le (r : DiagRow) (ρ d : Rat) (rs : List Rat) {hc ha ht hρ hd : Nat}
    (hcH : Height hc r.constant) (haH : ∀ a, a∈r.coefficients → Height ha a)
    (htH : ∀ t, t∈rs → Height ht t) (hρH : Height hρ ρ) (hdH : Height hd d) :
    coefHt (expandRow r (rs.map fun t => ρ*t) d)≤
      max (hc+2*hρ+rs.length*(ha+2*ht+1)+1) (2*ha+hρ+ht+3*hd+2)+1 := by
  unfold coefHt expandRow
  refine Nat.max_le.mpr ⟨by omega,?_⟩
  generalize (List.range (2*(rs.map fun t => ρ*t).length+1))=L
  induction L with
  | nil => exact Nat.zero_le _
  | cons k L ih =>
    simp only [List.map_cons] at ih ⊢
    rw [maxList_cons]
    exact Nat.max_le.mpr ⟨ratBits_le_of_height
      (expandCoeff_height r ρ d rs hcH haH htH hρH hdH k),ih⟩

/-- Every coefficient of every expanded row has `Height` equal to the closed form. -/
theorem mem_expandRow_height (r : DiagRow) (ρ d : Rat) (rs : List Rat) {hc ha ht hρ hd : Nat}
    (hcH : Height hc r.constant) (haH : ∀ a, a∈r.coefficients → Height ha a)
    (htH : ∀ t, t∈rs → Height ht t) (hρH : Height hρ ρ) (hdH : Height hd d)
    (q : Rat) (hq : q∈expandRow r (rs.map fun t => ρ*t) d) :
    Height (max (hc+2*hρ+rs.length*(ha+2*ht+1)+1) (2*ha+hρ+ht+3*hd+2)) q := by
  unfold expandRow at hq
  simp only [List.mem_map] at hq
  obtain ⟨k,_,rfl⟩ := hq
  exact expandCoeff_height r ρ d rs hcH haH htH hρH hdH k

/-- The stream height of a row list is at most `B+1` once every row's expansion has
coefficient height at most `B+1`. -/
theorem streamHeight_le (rows : List DiagRow) (base : List Rat) (d : Rat) (B : Nat)
    (h : ∀ r, r∈rows → coefHt (expandRow r base d)≤B+1) : streamHeight rows base d≤B+1 := by
  unfold streamHeight
  suffices ∀ acc, acc≤B+1 → rows.foldl (fun h r => max h (coefHt (expandRow r base d))) acc≤B+1 by
    exact this 1 (by omega)
  induction rows with
  | nil => intro acc hacc; simpa using hacc
  | cons r t ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (fun s hs => h s (by simp [hs])) _ (Nat.max_le.mpr ⟨hacc,h r (by simp)⟩)

theorem foldl_max_facts (base : List Rat) (d : Rat) (r : DiagRow) : ∀ (rows : List DiagRow) (acc : Nat),
    (r∈rows → coefHt (expandRow r base d)≤rows.foldl (fun h r => max h (coefHt (expandRow r base d))) acc) ∧
      acc≤rows.foldl (fun h r => max h (coefHt (expandRow r base d))) acc
  | [], acc => by simp
  | s::t, acc => by
    simp only [List.foldl_cons,List.mem_cons]
    have h1 := foldl_max_facts base d r t (max acc (coefHt (expandRow s base d)))
    refine ⟨?_,Nat.le_trans (Nat.le_max_left _ _) h1.2⟩
    rintro (rfl|hr')
    · exact Nat.le_trans (Nat.le_max_right _ _) h1.2
    · exact h1.1 hr'

/-- Each row's coefficient height is at most the stream height. -/
theorem coefHt_le_streamHeight (rows : List DiagRow) (base : List Rat) (d : Rat) (r : DiagRow)
    (hr : r∈rows) : coefHt (expandRow r base d)≤streamHeight rows base d :=
  (foldl_max_facts base d r rows 1).1 hr

theorem one_le_streamHeight (rows : List DiagRow) (base : List Rat) (d : Rat) :
    1≤streamHeight rows base d := by
  unfold streamHeight
  suffices ∀ acc, acc≤rows.foldl (fun h r => max h (coefHt (expandRow r base d))) acc from this 1
  induction rows with
  | nil => intro acc; simp
  | cons s t ih =>
    intro acc
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

end ConvexUnfolding.SectionI.HGT
