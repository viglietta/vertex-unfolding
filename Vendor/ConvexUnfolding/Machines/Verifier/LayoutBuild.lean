module

public import ConvexUnfolding.Machines.Verifier.LayoutPlace
public import ConvexUnfolding.Development.CandidateBounds

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered construction of the candidate layout with a size guard

Input: `encodeList ws`, where `ws` represents the ordered face records
(`LayoutPlace.RepRecord`). Output of `placedW`: `encodeList` of planar triangles.

Program. A guard word `guardW w` of length `16384*(|w|+1)^2+1` and value at
least `2^(16384*(|w|+1)^2)` is built by a registered context iteration. The root
is `rootW` of the first record; each later record is placed from the already
placed triangle at its (unary) parent position by `placeW`. Every new rational
coordinate is gcd-normalized (`SignedRationalNormalization.normalizeWord`) and
then kept only if its reduced numerator and denominator are below the guard
value (fields are then trimmed); otherwise it is replaced by `0`
(`clampQ0`). Each round therefore adds at most `180*|guard|+511` cells, on every
input word.

Proved:

* `placedW_polyTime : PolyTime placedW` on every input word (all-input bound of
  `LayoutTools.ctxIterate_polyTime`; no acceptance or validity premise).
* `placedW_spec`: if `ws` represents `recs` and
  `DeterministicTreeChecker.InputValid recs`, then the output is `encodeList ps`
  with `ps` representing `(List.range recs.length).map (candidate recs)`, the
  unchanged inherited candidate. The guard never fires on such inputs: this uses
  the inherited pre-acceptance bound `CandidateBounds.candidate_height`
  (`coordinateOnlyExponent`) and `coordinate_exponent_polynomial`, with the
  spatial height bound read off the input word length.

On inputs that are not `InputValid` the output carries no meaning (the guard may
fire); `DeterministicTreeChecker.check` is `false` on them through `checkInput`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.LayoutBuild

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionE.SignedRationalNormalization (encode signedValue)
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SupportingPlaneProgram
open ConvexUnfolding.SectionG.PairOverlap
open ConvexUnfolding.SectionG.LayoutTools
open ConvexUnfolding.SectionG.LayoutPlace
open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.RationalHeight

/-! ### Reduced fields and heights of represented rationals -/

theorem natAbs_signedInt (s : Bool) (k : Nat) : (signedInt s k).natAbs=k := by
  cases s <;> simp [signedInt]

/-- Coprime fields with positive denominator are the reduced numerator and denominator. -/
theorem reduced_fields (s : Bool) (n d : Complexity.Word) (hd : 0<value d)
    (hg : Nat.gcd (value n) (value d)=1) :
    (signedValue s n d).num.natAbs=value n ∧ (signedValue s n d).den=value d := by
  have hdz : value d≠0 := by omega
  have hg' : Nat.gcd (value d) (value n)=1 := by
    rw [Nat.gcd_comm]; exact hg
  rw [signedValue_eq, Rat.num_mkRat, Rat.den_mkRat]
  simp [hdz, hg', natAbs_signedInt]

theorem represents_height {x : Complexity.Word} {q : Rat} (h : Represents x q) :
    Height x.length q := by
  obtain ⟨s, n, d, rfl, hd, rfl⟩ := h
  have hn := value_lt_pow_length n
  have hdl := value_lt_pow_length d
  have hl : n.length≤(encode s n d).length ∧ d.length≤(encode s n d).length := by
    simp only [encode, Complexity.pairWords_length, List.length_cons, List.length_nil]
    omega
  have hn2 : 2^n.length≤2^(encode s n d).length := Nat.pow_le_pow_right (by decide) hl.1
  have hd2 : 2^d.length≤2^(encode s n d).length := Nat.pow_le_pow_right (by decide) hl.2
  rw [signedValue_eq]
  exact mkRat_bound _ _ _ hd (by rw [natAbs_signedInt]; omega) (by omega)

theorem first_length (w : Complexity.Word) : (firstWord w).length≤w.length := by
  have := projections_length w; omega
theorem second_length (w : Complexity.Word) : (secondWord w).length≤w.length := by
  have := projections_length w; omega

theorem point_height {v : Complexity.Word} {p : RationalArea.Q3} (h : RepresentsPoint v p) :
    SpatialInputBounds.Point3Height v.length p := by
  have h1 := first_length v
  have h2 := first_length (secondWord v)
  have h3 := second_length (secondWord v)
  have h4 := second_length v
  exact ⟨height_mono (represents_height h.1) h1,
    height_mono (represents_height h.2.1) (by omega),
    height_mono (represents_height h.2.2) (by omega)⟩

theorem record_height {rW : Complexity.Word} {r : DeterministicTreeChecker.FaceRecord}
    (h : RepRecord rW r) : SpatialInputBounds.SpatialHeight rW.length r.triangle := by
  have hs := h.1
  have h0 := first_length rW
  have h1 := first_length (recTri rW)
  have h2 := first_length (secondWord (recTri rW))
  have h3 := second_length (secondWord (recTri rW))
  have h4 := second_length (recTri rW)
  exact ⟨SpatialInputBounds.point3_height_mono (point_height hs.1) (by simp only [recTri] at *; omega),
    SpatialInputBounds.point3_height_mono (point_height hs.2.1) (by simp only [recTri] at *; omega),
    SpatialInputBounds.point3_height_mono (point_height hs.2.2) (by simp only [recTri] at *; omega)⟩

theorem getD_length_le (ws : List Complexity.Word) (i : Nat) :
    (ws.getD i []).length≤(encodeList ws).length := by
  induction ws generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp [encodeList, Complexity.pairWords_length]; omega
    | succ i =>
      have := ih i
      simp only [List.getD_cons_succ, encodeList, Complexity.pairWords_length]
      omega

/-! ### Normalization with a size guard -/

def nrm (x : Prog) : Prog := fun w => SignedRationalNormalization.normalizeWord (x w)

theorem nrm_polyTime (x : Prog) (hx : PolyTime x) : PolyTime (nrm x) :=
  polyTime_comp (g:=SignedRationalNormalization.normalizeWord)
    SignedRationalNormalization.normalizeWord_polyTime hx

def gX : Prog := nrm secondWord
def gN : Prog := fun w => numerator (gX w)
def gD : Prog := fun w => denominator (gX w)

/-- On `pairWords P x`: normalize `x`; keep it (with trimmed fields) when both
reduced fields are below `value P`, otherwise return zero. -/
def clampQ0 : Prog :=
  condWord (combine (· && ·) (lessOf gN firstWord) (lessOf gD firstWord))
    (pairWith (combine (fun a _ => a) (fun w => sign (gX w)) (fun w => sign (gX w)))
      (pairWith (fun w => trim (gN w)) (fun w => trim (gD w))))
    zeroW

theorem gX_polyTime : PolyTime gX := nrm_polyTime _ secondWord_polyTime
theorem gN_polyTime : PolyTime gN := polyTime_comp (g:=numerator) numerator_polyTime gX_polyTime
theorem gD_polyTime : PolyTime gD := polyTime_comp (g:=denominator) denominator_polyTime gX_polyTime

theorem clampQ0_polyTime : PolyTime clampQ0 :=
  condWord_polyTime _ _ _
    (combine_polyTime _ _ _ (lessOf_polyTime _ _ gN_polyTime firstWord_polyTime)
      (lessOf_polyTime _ _ gD_polyTime firstWord_polyTime))
    (pairWith_polyTime _ _
      (combine_polyTime _ _ _ (polyTime_comp (g:=sign) sign_polyTime gX_polyTime)
        (polyTime_comp (g:=sign) sign_polyTime gX_polyTime))
      (pairWith_polyTime _ _ (polyTime_comp (g:=trim) trim_polyTime gN_polyTime)
        (polyTime_comp (g:=trim) trim_polyTime gD_polyTime)))
    zeroW_polyTime

theorem clampQ0_length (v : Complexity.Word) :
    (clampQ0 v).length≤3*(firstWord v).length+8 := by
  rw [clampQ0, condWord_spec, combine_spec, lessOf_spec, lessOf_spec]
  by_cases h : (decide (value (gN v)<value (firstWord v)) &&
      decide (value (gD v)<value (firstWord v)))=true
  · simp only [List.headD_cons, h, ite_true]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := value_lt_pow_length (firstWord v)
    have hn := trim_length_of_value_lt (gN v) (firstWord v).length (by omega)
    have hd := trim_length_of_value_lt (gD v) (firstWord v).length (by omega)
    simp only [pairWith, combine_spec, Complexity.pairWords_length, List.length_cons,
      List.length_nil]
    omega
  · simp only [Bool.not_eq_true] at h
    simp only [List.headD_cons, h, Bool.false_eq_true, ite_false]
    simp [zeroW, constWord, encode, Complexity.pairWords_length]

theorem clampQ0_rep (P x : Complexity.Word) (q : Rat) (hx : Represents x q)
    (hn : q.num.natAbs<value P) (hd : q.den<value P) :
    Represents (clampQ0 (pairWords P x)) q := by
  obtain ⟨s, n, d, rfl, hdpos, rfl⟩ := hx
  have hnorm := SignedRationalNormalization.normalizeWord_encoded s n d
  have hval := SignedRationalNormalization.normalized_value s n d hdpos
  obtain ⟨_, _, hdq, hg, _⟩ := SignedRationalNormalization.normalized_fields s n d hdpos
  obtain ⟨hnum, hden⟩ := reduced_fields _ _ _ hdq hg
  rw [hval] at hnum hden
  have hgX : gX (pairWords P (encode s n d))=
      encode (s && decide (0<value n)) (quotient n (gcdWords n d)) (quotient d (gcdWords n d)) := by
    simp only [gX, nrm, secondWord_pair, hnorm]
  have hgN : gN (pairWords P (encode s n d))=quotient n (gcdWords n d) := by
    simp only [gN, hgX, numerator_encode]
  have hgD : gD (pairWords P (encode s n d))=quotient d (gcdWords n d) := by
    simp only [gD, hgX, denominator_encode]
  have htest : (decide (value (quotient n (gcdWords n d))<value P) &&
      decide (value (quotient d (gcdWords n d))<value P))=true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega⟩
  rw [clampQ0, condWord_spec, combine_spec, lessOf_spec, lessOf_spec, hgN, hgD, firstWord_pair]
  simp only [List.headD_cons, htest, ite_true]
  simp only [pairWith, combine_spec, hgX, sign_encode, List.headD_cons, hgN, hgD]
  refine ⟨s && decide (0<value n), trim (quotient n (gcdWords n d)),
    trim (quotient d (gcdWords n d)), rfl, by rw [trim_value]; exact hdq, ?_⟩
  rw [← hval]
  simp only [signedValue, trim_value]

/-- On `pairWords P point`. -/
def clampPt0 : Prog :=
  pairWith (fun v => clampQ0 (pairWords (firstWord v) (firstWord (secondWord v))))
    (fun v => clampQ0 (pairWords (firstWord v) (secondWord (secondWord v))))

/-- On `pairWords P triangle`. -/
def clampTri0 : Prog :=
  pairWith (fun v => clampPt0 (pairWords (firstWord v) (firstWord (secondWord v))))
    (pairWith (fun v => clampPt0 (pairWords (firstWord v) (firstWord (secondWord (secondWord v)))))
      (fun v => clampPt0 (pairWords (firstWord v) (secondWord (secondWord (secondWord v))))))

theorem clampPt0_polyTime : PolyTime clampPt0 :=
  pairWith_polyTime _ _
    (polyTime_comp (g:=clampQ0) clampQ0_polyTime
      (pairWith_polyTime _ _ firstWord_polyTime (firstWord_polyTime.comp secondWord_polyTime)))
    (polyTime_comp (g:=clampQ0) clampQ0_polyTime
      (pairWith_polyTime _ _ firstWord_polyTime (secondWord_polyTime.comp secondWord_polyTime)))

theorem clampTri0_polyTime : PolyTime clampTri0 :=
  pairWith_polyTime _ _
    (polyTime_comp (g:=clampPt0) clampPt0_polyTime
      (pairWith_polyTime _ _ firstWord_polyTime (firstWord_polyTime.comp secondWord_polyTime)))
    (pairWith_polyTime _ _
      (polyTime_comp (g:=clampPt0) clampPt0_polyTime
        (pairWith_polyTime _ _ firstWord_polyTime
          (firstWord_polyTime.comp (secondWord_polyTime.comp secondWord_polyTime))))
      (polyTime_comp (g:=clampPt0) clampPt0_polyTime
        (pairWith_polyTime _ _ firstWord_polyTime
          (secondWord_polyTime.comp (secondWord_polyTime.comp secondWord_polyTime)))))

theorem clampPt0_length (v : Complexity.Word) :
    (clampPt0 v).length≤9*(firstWord v).length+25 := by
  have h1 := clampQ0_length (pairWords (firstWord v) (firstWord (secondWord v)))
  have h2 := clampQ0_length (pairWords (firstWord v) (secondWord (secondWord v)))
  simp only [firstWord_pair] at h1 h2
  simp only [clampPt0, pairWith, Complexity.pairWords_length]
  omega

theorem clampTri0_length (v : Complexity.Word) :
    (clampTri0 v).length≤45*(firstWord v).length+127 := by
  have h1 := clampPt0_length (pairWords (firstWord v) (firstWord (secondWord v)))
  have h2 := clampPt0_length (pairWords (firstWord v) (firstWord (secondWord (secondWord v))))
  have h3 := clampPt0_length (pairWords (firstWord v) (secondWord (secondWord (secondWord v))))
  simp only [firstWord_pair] at h1 h2 h3
  simp only [clampTri0, pairWith, Complexity.pairWords_length]
  omega

/-- All six reduced coordinate fields are below a bound. -/
def TriBelow (M : Nat) (t : Triangle Rat) : Prop :=
  t.a.1.num.natAbs<M ∧ t.a.1.den<M ∧ t.a.2.num.natAbs<M ∧ t.a.2.den<M ∧
  t.b.1.num.natAbs<M ∧ t.b.1.den<M ∧ t.b.2.num.natAbs<M ∧ t.b.2.den<M ∧
  t.c.1.num.natAbs<M ∧ t.c.1.den<M ∧ t.c.2.num.natAbs<M ∧ t.c.2.den<M

theorem clampTri0_rep (P tW : Complexity.Word) (t : Triangle Rat) (ht : RepTri tW t)
    (hb : TriBelow (value P) t) : RepTri (clampTri0 (pairWords P tW)) t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hb
  simp only [RepTri, RepPt, clampTri0, clampPt0, pairWith, firstWord_pair, secondWord_pair]
  exact ⟨⟨clampQ0_rep _ _ _ ht.1.1 h1 h2, clampQ0_rep _ _ _ ht.1.2 h3 h4⟩,
    ⟨clampQ0_rep _ _ _ ht.2.1.1 h5 h6, clampQ0_rep _ _ _ ht.2.1.2 h7 h8⟩,
    ⟨clampQ0_rep _ _ _ ht.2.2.1 h9 h10, clampQ0_rep _ _ _ ht.2.2.2 h11 h12⟩⟩

theorem triBelow_of_height (E M : Nat) (t : Triangle Rat) (h : RootEncoding.TriangleHeight E t)
    (hM : 2^E<M) : TriBelow M t := by
  have ha := h 0
  have hb := h 1
  have hc := h 2
  simp only [RationalTreeDevelopment.corner] at ha hb hc
  simp at ha hb hc
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ha
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hb
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hc
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega⟩

/-! ### The guard word -/

def dbl (f : Prog) : Prog := fun w => appendWord (pairWords (f w) (f w))

def dblN : Nat → Prog → Prog
  | 0, f => f
  | k+1, f => dbl (dblN k f)

theorem dblN_polyTime (k : Nat) (f : Prog) (hf : PolyTime f) : PolyTime (dblN k f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    have h := polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime _ _ ih ih)
    exact polyTime_congr (fun w => rfl) h

theorem dblN_length (k : Nat) (f : Prog) (w : Complexity.Word) :
    (dblN k f w).length=2^k*(f w).length := by
  induction k with
  | zero => simp [dblN]
  | succ k ih =>
    simp only [dblN, dbl, appendWord_pair, List.length_append, ih, Nat.pow_succ]
    rw [Nat.mul_comm (2^k) 2, Nat.mul_assoc]
    omega

def zW : Prog := dblN 14 consTrue
def gP : Prog := fun a => appendWord (pairWords (secondWord a) (firstWord a))
def guardIter : Prog := iterateWith (ctxStep gP) (fun w => pairWords (zW w) []) consTrue
def guardW : Prog := fun w => appendWord (pairWords (secondWord (guardIter w)) [true])

theorem zW_length (w : Complexity.Word) : (zW w).length=16384*(w.length+1) := by
  rw [zW, dblN_length, consTrue_spec]
  rfl

theorem gP_polyTime : PolyTime gP := by
  have h := polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime _ _ secondWord_polyTime firstWord_polyTime)
  exact polyTime_congr (fun w => rfl) h

theorem guardW_polyTime : PolyTime guardW := by
  have hz : PolyTime zW := dblN_polyTime 14 consTrue consTrue_polyTime
  have hit : PolyTime guardIter :=
    iterateWith_polyTime _ _ _
      (ctxIterate_polyTime gP gP_polyTime 1 0 (by intro a; simp [gP]))
      (pairWith_polyTime _ _ hz RegisteredBooleanWords.emptyWord_polyTime) consTrue_polyTime
  have h := polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime _ _ (polyTime_comp (g:=secondWord) secondWord_polyTime hit)
      (constWord_polyTime [true]))
  exact polyTime_congr (fun w => rfl) h

theorem guard_iter_length (Z : Complexity.Word) : ∀ i,
    (secondWord (iter (ctxStep gP) i (pairWords Z []))).length=i*Z.length := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iter_succ_outer, ctxStep_second, gP]
    simp only [appendWord_pair, List.length_append, ih, iter_ctx_first, firstWord_pair]
    rw [Nat.add_mul, Nat.one_mul]

theorem value_append_true (X : Complexity.Word) : value (X++[true])=value X+2^X.length := by
  induction X with
  | nil => rfl
  | cons b X ih =>
    simp only [List.cons_append, value, ih, List.length_cons, Nat.pow_succ]
    omega

theorem guardW_value (w : Complexity.Word) : 2^(16384*(w.length+1)*(w.length+1))≤value (guardW w) := by
  have hl : (secondWord (guardIter w)).length=16384*(w.length+1)*(w.length+1) := by
    rw [guardIter, iterateWith, consTrue_spec, guard_iter_length, zW_length]
    simp only [List.length_cons]
    rw [Nat.mul_comm]
  rw [guardW, appendWord_pair, value_append_true, hl]
  omega

/-! ### The layout loop -/

def placedOf : Prog := fun a => firstWord (secondWord a)
def remOf : Prog := fun a => secondWord (secondWord a)
def recOf : Prog := fun a => firstWord (remOf a)
def parentOf : Prog := fun a => nthWord (pairWords (placedOf a) (recParent (recOf a)))
def newTri : Prog := fun a => clampTri0 (pairWords (firstWord a) (placeW (pairWords (parentOf a) (recOf a))))
def productive : Prog := fun a => pairWords (snocW (pairWords (placedOf a) (newTri a))) (secondWord (remOf a))

/-- One round on `pairWords guard (pairWords placed remaining)`. -/
def stepG : Prog := condWord (fun a => nonemptyWord (remOf a)) productive secondWord
def layoutStep : Prog := ctxStep stepG

theorem placedOf_polyTime : PolyTime placedOf := firstWord_polyTime.comp secondWord_polyTime
theorem remOf_polyTime : PolyTime remOf := secondWord_polyTime.comp secondWord_polyTime
theorem recOf_polyTime : PolyTime recOf := polyTime_comp (g:=firstWord) firstWord_polyTime remOf_polyTime
theorem parentOf_polyTime : PolyTime parentOf :=
  polyTime_comp (g:=nthWord) nthWord_polyTime
    (pairWith_polyTime _ _ placedOf_polyTime (polyTime_comp (g:=recParent) recParent_polyTime recOf_polyTime))
theorem newTri_polyTime : PolyTime newTri :=
  polyTime_comp (g:=clampTri0) clampTri0_polyTime
    (pairWith_polyTime _ _ firstWord_polyTime
      (polyTime_comp (g:=placeW) placeW_polyTime
        (pairWith_polyTime _ _ parentOf_polyTime recOf_polyTime)))
theorem productive_polyTime : PolyTime productive :=
  pairWith_polyTime _ _
    (polyTime_comp (g:=snocW) snocW_polyTime (pairWith_polyTime _ _ placedOf_polyTime newTri_polyTime))
    (polyTime_comp (g:=secondWord) secondWord_polyTime remOf_polyTime)
theorem stepG_polyTime : PolyTime stepG :=
  condWord_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime remOf_polyTime)
    productive_polyTime secondWord_polyTime

theorem newTri_length (a : Complexity.Word) : (newTri a).length≤45*(firstWord a).length+127 := by
  have h := clampTri0_length (pairWords (firstWord a) (placeW (pairWords (parentOf a) (recOf a))))
  rw [firstWord_pair] at h
  exact h

theorem stepG_length (a : Complexity.Word) :
    (stepG a).length≤(secondWord a).length+180*(firstWord a).length+511 := by
  rw [stepG, condWord_spec]
  split
  · have hm := pair_measure (secondWord a)
    have hn := newTri_length a
    have hr := second_length (remOf a)
    simp only [productive, snocW, appendWord_pair, Complexity.pairWords_length, List.length_append,
      firstWord_pair, secondWord_pair, List.length_nil]
    simp only [placedOf, remOf] at hm hr ⊢
    omega
  · omega

theorem layoutStep_iter_polyTime : PolyTime (iterateWord layoutStep) :=
  ctxIterate_polyTime stepG stepG_polyTime 180 511 stepG_length

/-- Initial state on the record list `w`. -/
def layoutInit : Prog := fun w =>
  pairWords (guardW w) (pairWords (pairWords (clampTri0 (pairWords (guardW w) (rootW (firstWord w)))) [])
    (secondWord w))

theorem layoutInit_polyTime : PolyTime layoutInit := by
  have h := pairWith_polyTime _ _ guardW_polyTime
    (pairWith_polyTime _ _
      (pairWith_polyTime _ _
        (polyTime_comp (g:=clampTri0) clampTri0_polyTime
          (pairWith_polyTime _ _ guardW_polyTime
            (polyTime_comp (g:=rootW) rootW_polyTime firstWord_polyTime)))
        RegisteredBooleanWords.emptyWord_polyTime)
      secondWord_polyTime)
  exact polyTime_congr (fun w => rfl) h

/-- The placed triangles, in record order. -/
def placedW : Prog := fun w => placedOf (iterateWith layoutStep layoutInit (fun w => w) w)

theorem placedW_polyTime : PolyTime placedW :=
  polyTime_comp (g:=placedOf) placedOf_polyTime
    (iterateWith_polyTime _ _ _ layoutStep_iter_polyTime layoutInit_polyTime polyTime_id)

/-! ### Meaning of the loop on valid represented inputs -/

theorem iter_add (f : Complexity.Word → Complexity.Word) (m n : Nat) (a : Complexity.Word) :
    iter f (m+n) a=iter f n (iter f m a) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [show m+1+n=(m+n)+1 by omega, iter_succ, ih, ← iter_succ]

theorem layoutStep_idle (P X : Complexity.Word) :
    layoutStep (pairWords P (pairWords X []))=pairWords P (pairWords X []) := by
  simp [layoutStep, ctxStep, pairWith, stepG, condWord_spec, nonemptyWord_spec, remOf]

theorem iter_idle (P X : Complexity.Word) : ∀ n,
    iter layoutStep n (pairWords P (pairWords X []))=pairWords P (pairWords X []) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_succ, layoutStep_idle, ih]

theorem layoutStep_cons (P : Complexity.Word) (ps : List Complexity.Word) (r : Complexity.Word)
    (rs : List Complexity.Word) :
    layoutStep (pairWords P (pairWords (encodeList ps) (encodeList (r::rs))))=
      pairWords P (pairWords
        (encodeList (ps++[clampTri0 (pairWords P
          (placeW (pairWords (ps.getD (recParent r).length []) r)))]))
        (encodeList rs)) := by
  simp only [layoutStep, ctxStep, pairWith, firstWord_pair, stepG, condWord_spec, remOf,
    secondWord_pair, nonemptyWord_spec, pairWords_ne_nil, ne_eq, not_false_eq_true, decide_true,
    List.headD_cons, ite_true, productive, placedOf, newTri, parentOf, recOf, encodeList,
    firstWord_pair, nthWord_spec, snocW_spec]

theorem drop_getD_cons {α : Type} (xs : List α) (d : α) (i : Nat) (hi : i<xs.length) :
    xs.drop i=xs.getD i d::xs.drop (i+1) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih i (by simpa using hi)

theorem range_succ_map {β : Type} (k : Nat) (f : Nat → β) :
    (List.range (k+1)).map f=(List.range k).map f++[f k] := by
  rw [List.range_succ, List.map_append]
  rfl

open DeterministicTreeChecker in
/-- The loop invariant: after `k` rounds the placed list represents the first
`k+1` candidate faces and the remaining records start at position `k+1`. -/
theorem layout_invariant (P : Complexity.Word) (ws : List Complexity.Word) (recs : Input)
    (hrec : Rel2 RepRecord ws recs) (hv : InputValid recs)
    (hbelow : ∀ i, i<recs.length → TriBelow (value P) (candidate recs i))
    (p0 : Complexity.Word) (h0 : RepTri p0 (candidate recs 0)) :
    ∀ k, k+1≤recs.length → ∃ ps,
      iter layoutStep k (pairWords P (pairWords (encodeList [p0]) (encodeList (ws.drop 1))))=
        pairWords P (pairWords (encodeList ps) (encodeList (ws.drop (k+1)))) ∧
      Rel2 RepTri ps ((List.range (k+1)).map (candidate recs)) := by
  have hlen : ws.length=recs.length := LayoutTools.Rel2.length_eq hrec
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[p0], rfl, Rel2.cons h0 Rel2.nil⟩
  | succ k ih =>
    intro hk
    obtain ⟨ps, hiter, hps⟩ := ih (by omega)
    have hi : k+1<ws.length := by omega
    rw [iter_succ_outer, hiter, drop_getD_cons ws [] (k+1) hi, layoutStep_cons]
    refine ⟨_, rfl, ?_⟩
    rw [range_succ_map]
    apply LayoutTools.Rel2.snoc hps
    -- the record at position `k+1`
    have hr : RepRecord (ws.getD (k+1) []) (recs.getD (k+1) defaultRecord) :=
      LayoutTools.Rel2.getD hrec [] defaultRecord (k+1) hi
    have hlink := hv.2.2 (k+1) (by omega) (by omega)
    have hpar : parent recs (k+1)<k+1 := hlink.1
    have hplen : (recParent (ws.getD (k+1) [])).length=parent recs (k+1) := by
      rw [hr.2.2.1, List.length_replicate]; rfl
    have hpsl : ps.length=k+1 := by
      have := LayoutTools.Rel2.length_eq hps
      simpa using this
    have hparent : RepTri (ps.getD (parent recs (k+1)) []) (candidate recs (parent recs (k+1))) := by
      have := LayoutTools.Rel2.getD hps [] (candidate recs 0) (parent recs (k+1)) (by omega)
      rwa [LayoutScan.getD_range_map _ _ _ _ hpar] at this
    rw [hplen]
    have hplace := placeW_rep _ _ _ _ hparent hr
    have hcand := TargetRuntime.CandidateGeometry.candidate_child recs (k+1) (by omega) (by omega) hpar
    have hc : RepTri (placeW (pairWords (ps.getD (parent recs (k+1)) []) (ws.getD (k+1) [])))
        (candidate recs (k+1)) := by
      rw [hcand]
      exact hplace
    exact clampTri0_rep _ _ _ hc (hbelow (k+1) (by omega))

open DeterministicTreeChecker in
/-- Meaning of the registered layout on valid represented inputs. -/
theorem placedW_spec (ws : List Complexity.Word) (recs : Input)
    (hrec : Rel2 RepRecord ws recs) (hv : InputValid recs) :
    ∃ ps, placedW (encodeList ws)=encodeList ps ∧
      Rel2 RepTri ps ((List.range recs.length).map (candidate recs)) := by
  have hlen : ws.length=recs.length := LayoutTools.Rel2.length_eq hrec
  have hF : 0<recs.length := hv.1
  generalize hw : encodeList ws=w
  -- spatial heights from the input length
  have hs : ∀ i, i<recs.length → SpatialInputBounds.SpatialHeight w.length (face recs i) := by
    intro i hi
    have hr : RepRecord (ws.getD i []) (recs.getD i defaultRecord) :=
      LayoutTools.Rel2.getD hrec [] defaultRecord i (by omega)
    have h := record_height hr
    have hle := getD_length_le ws i
    rw [hw] at hle
    exact ⟨SpatialInputBounds.point3_height_mono h.1 hle,
      SpatialInputBounds.point3_height_mono h.2.1 hle,
      SpatialInputBounds.point3_height_mono h.2.2 hle⟩
  have hFL : recs.length≤w.length := by
    have := encodeList_length ws
    rw [hw] at this
    omega
  have hE : AreaHeight.coordinateOnlyExponent recs.length w.length<
      16384*(w.length+1)*(w.length+1) := by
    have h1 := TargetRuntime.CandidateBounds.coordinate_exponent_polynomial recs.length w.length
    have h2 : 15000*(recs.length+1)*(w.length+1)≤15000*(w.length+1)*(w.length+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have h3 : 15000*(w.length+1)*(w.length+1)<16384*(w.length+1)*(w.length+1) := by
      have : 0<(w.length+1)*(w.length+1) := Nat.mul_pos (by omega) (by omega)
      rw [Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by decide) this
    omega
  have hguard : 2^(AreaHeight.coordinateOnlyExponent recs.length w.length)<value (guardW w) := by
    have h1 := guardW_value w
    have h2 : 2^(AreaHeight.coordinateOnlyExponent recs.length w.length)<
        2^(16384*(w.length+1)*(w.length+1)) :=
      Nat.pow_lt_pow_right (by decide) hE
    omega
  have hbelow : ∀ i, i<recs.length → TriBelow (value (guardW w)) (candidate recs i) := by
    intro i hi
    exact triBelow_of_height _ _ _
      (TargetRuntime.CandidateBounds.candidate_height recs w.length hv hs i hi) hguard
  -- the root
  obtain ⟨r0, rs, hws⟩ : ∃ r0 rs, ws=r0::rs := by
    cases ws with
    | nil => simp at hlen; omega
    | cons r0 rs => exact ⟨r0, rs, rfl⟩
  have hr0 : RepRecord r0 (recs.getD 0 defaultRecord) := by
    have := LayoutTools.Rel2.getD hrec [] defaultRecord 0 (by omega)
    simpa [hws] using this
  have hroot : RepTri (rootW r0) (candidate recs 0) := by
    rw [candidate_root]
    exact rootW_rep r0 _ hr0
  have hp0 := clampTri0_rep (guardW w) _ _ hroot (hbelow 0 hF)
  have hfirst : firstWord w=r0 := by rw [← hw, hws]; simp [encodeList]
  have hsecond : secondWord w=encodeList (ws.drop 1) := by rw [← hw, hws]; simp [encodeList]
  obtain ⟨ps, hiter, hps⟩ := layout_invariant (guardW w) ws recs hrec hv hbelow _ hp0
    (recs.length-1) (by omega)
  refine ⟨ps, ?_, ?_⟩
  · have hcount : w.length=(recs.length-1)+(w.length-(recs.length-1)) := by omega
    have hdrop : ws.drop (recs.length-1+1)=[] := by
      apply List.drop_eq_nil_of_le; omega
    rw [placedW, iterateWith]
    change placedOf (iter layoutStep w.length (layoutInit w))=encodeList ps
    have hinit : layoutInit w=pairWords (guardW w)
        (pairWords (encodeList [clampTri0 (pairWords (guardW w) (rootW r0))])
          (encodeList (ws.drop 1))) := by
      simp only [layoutInit, hfirst, hsecond, encodeList]
    rw [hinit, hcount, iter_add, hiter, hdrop]
    simp only [encodeList]
    rw [iter_idle]
    simp [placedOf]
  · have : recs.length-1+1=recs.length := by omega
    rwa [this] at hps

end ConvexUnfolding.SectionG.LayoutBuild
