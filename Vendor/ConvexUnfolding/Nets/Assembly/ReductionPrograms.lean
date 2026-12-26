module

public import ConvexUnfolding.Nets.Assembly.SourceShape
public import ConvexUnfolding.Nets.Assembly.TargetClassificationFromReduction

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered query and factor programs around the missing constructor

Proved here, unconditionally and for every input word:

* `queryW body`: the registered query `x ↦ if parse x succeeds then body x else [false]`;
  `queryW_polyTime` (from `PolyTime body`), `queryW_valid`, `queryW_invalid`,
  and `count_false : BinaryTarget.count [false] = 0`.
* `factorW gRaw`: the registered factor `x ↦ 2^r(x) · max 1 (value (gRaw x))`
  (binary, little-endian), where `r(x)` is the unary output of
  `SourceShape.triplesW`; `factorW_polyTime` (from `PolyTime gRaw`),
  `factorW_pos` (positivity on every input, with no hypothesis),
  `factorW_value_valid` (`r(x)` is the number of owner doublets of the
  unchanged compiled source).

Conditional (the hypotheses are explicit arguments, never structure fields):

* `reduction_from_count_identity`: from a registered constructor `body`, a
  registered normalizer program `gRaw`, and the single count identity
  `count (body x) = 2^r · max 1 (value (gRaw x)) · #SAT(x)` on valid source
  words, a term of `MultiplicativePolyReduction BinarySource.count BinaryTarget.count`;
* `reduction_from_theorems_B_C`: the same from Theorem B (`0 < value (gRaw x)`)
  and Theorem C (`count (body x) = 2^r · value (gRaw x) · #SAT(x)`);
* the corresponding classification corollaries.

-/

@[expose] public section
namespace ConvexUnfolding.SectionH.Reduction.Programs

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.MachineCounting
open ConvexUnfolding.SectionH.Reduction.SourceShape

/-! ### `max 1 (value g)` -/

def maxOneW (g : W → W) : W → W := condWord (lessOf g (constWord [true])) (constWord [true]) g

theorem maxOneW_polyTime (g : W → W) (hg : PolyTime g) : PolyTime (maxOneW g) :=
  condWord_polyTime _ _ _ (lessOf_polyTime _ _ hg (constWord_polyTime _)) (constWord_polyTime _) hg

theorem maxOneW_value (g : W → W) (w : W) : value (maxOneW g w)=max 1 (value (g w)) := by
  have h1 : value [true]=1 := rfl
  rw [maxOneW,condWord_spec,lessOf_spec]
  by_cases h : value (g w)<1
  · simp only [constWord,h1,h,decide_true,List.headD_cons,ite_true]
    omega
  · simp only [constWord,h1,h,decide_false,List.headD_cons]
    simp only [Bool.false_eq_true,ite_false]
    omega

/-! ### Multiplication by `2^k`: prepend `k` zero bits -/

def consFalse : W → W := catW (constWord [false]) (fun w => w)

theorem consFalse_spec (w : W) : consFalse w=false::w := by
  simp [consFalse,catW_spec,constWord]

theorem consFalse_polyTime : PolyTime consFalse :=
  catW_polyTime _ _ (constWord_polyTime _) polyTime_id

theorem value_iter_consFalse : ∀(k : Nat) (a : W), value (iter consFalse k a)=2^k*value a := by
  intro k
  induction k with
  | zero => intro a; simp [iter]
  | succ k ih =>
    intro a
    have hv : value (false::a)=bit false+2*value a := rfl
    have hb : bit false=0 := rfl
    rw [iter_succ,ih,consFalse_spec,hv,hb,Nat.zero_add,Nat.pow_succ,Nat.mul_assoc]

/-! ### The factor program -/

/-- `2^r(x) · max 1 (value (gRaw x))`, with `r(x) = (triplesW x).length`. -/
def factorW (gRaw : W → W) (x : W) : W := iterateWord consFalse (pairWith (maxOneW gRaw) triplesW x)

theorem factorW_polyTime (gRaw : W → W) (hg : PolyTime gRaw) : PolyTime (factorW gRaw) :=
  polyTime_comp (g:=iterateWord consFalse)
    (iterateWord_polyTime_of_additive consFalse consFalse_polyTime 1
      (fun a => by rw [consFalse_spec]; simp))
    (pairWith_polyTime _ _ (maxOneW_polyTime gRaw hg) triplesW_polyTime)

theorem factorW_value (gRaw : W → W) (x : W) :
    value (factorW gRaw x)=2^(triplesW x).length*max 1 (value (gRaw x)) := by
  rw [factorW,pairWith,iterateWord_pair,value_iter_consFalse,maxOneW_value]

/-- The factor is positive on every input word, with no hypothesis. -/
theorem factorW_pos (gRaw : W → W) (x : W) : 0<value (factorW gRaw x) := by
  rw [factorW_value]
  exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)

theorem factorW_value_valid (gRaw : W → W) (x : W) (src : BinarySource.Source)
    (h : BinarySource.parse x=some src) :
    value (factorW gRaw x)=2^(BinarySource.compileSource src).triples*max 1 (value (gRaw x)) := by
  rw [factorW_value,triplesW_length x src h]

/-! ### The query program -/

/-- `body x` on valid CNS words, the unparseable target word `[false]` otherwise. -/
def queryW (body : W → W) : W → W := condWord sourceTag body (constWord [false])

theorem queryW_polyTime (body : W → W) (hbody : PolyTime body) : PolyTime (queryW body) :=
  condWord_polyTime _ _ _ sourceTag_polyTime hbody (constWord_polyTime _)

theorem queryW_valid (body : W → W) (x : W) (src : BinarySource.Source)
    (h : BinarySource.parse x=some src) : queryW body x=body x := by
  rw [queryW,condWord_spec,sourceTag_spec,h]
  rfl

theorem queryW_invalid (body : W → W) (x : W) (h : BinarySource.parse x=none) :
    queryW body x=[false] := by
  rw [queryW,condWord_spec,sourceTag_spec,h]
  rfl

theorem target_parse_false : BinaryTarget.parse [false]=none := by
  have hm : ¬([false] : W)=BinaryTarget.magic := by
    intro h
    have := congrArg List.length h
    rw [BinaryTarget.magic_length] at this
    simp at this
  unfold BinaryTarget.parse
  simp [hm]

/-- The word `[false]` is not a target instance. -/
theorem count_false : BinaryTarget.count [false]=0 :=
  BinaryTarget.invalid_count_zero [false] (by simp [BinaryTarget.parseMesh,target_parse_false])

/-! ### The multiplicative reduction from the count identity -/

/-- **Reduction from the count identity.** The only hypotheses are a registered
constructor `body`, a registered normalizer program `gRaw`, and the count
identity on valid source words. Invalid source words, the factor `2^r`, the
positivity of the factor and the running time of query and factor are
discharged. -/
theorem reduction_from_count_identity (body gRaw : W → W)
    (hbody : PolyTime body) (hg : PolyTime gRaw)
    (hcount : ∀x src, BinarySource.parse x=some src →
      BinaryTarget.count (body x)=
        2^(BinarySource.compileSource src).triples*max 1 (value (gRaw x))*BinarySource.count x) :
    MultiplicativePolyReduction BinarySource.count BinaryTarget.count := by
  refine ⟨queryW body,factorW gRaw,queryW_polyTime body hbody,factorW_polyTime gRaw hg,
    factorW_pos gRaw,?_⟩
  intro x
  cases h : BinarySource.parse x with
  | none =>
    rw [queryW_invalid body x h,count_false,(BinarySource.malformed_zero x h).1]
    simp
  | some src =>
    rw [queryW_valid body x src h,hcount x src h,factorW_value_valid gRaw x src h]

/-- **Reduction from Theorems B and C.** `hB`: the normalizer is positive
(prose Theorem B, `G_raw ≥ 1`); `hC`: the count identity
`count (body x) = 2^r · G_raw · #SAT(x)` (prose Theorem C with V). -/
theorem reduction_from_theorems_B_C (body gRaw : W → W)
    (hbody : PolyTime body) (hg : PolyTime gRaw)
    (hB : ∀x src, BinarySource.parse x=some src → 0<value (gRaw x))
    (hC : ∀x src, BinarySource.parse x=some src →
      BinaryTarget.count (body x)=
        2^(BinarySource.compileSource src).triples*value (gRaw x)*BinarySource.count x) :
    MultiplicativePolyReduction BinarySource.count BinaryTarget.count :=
  reduction_from_count_identity body gRaw hbody hg (by
    intro x src h
    rw [hC x src h,Nat.max_eq_right (hB x src h)])

theorem classification_from_count_identity (body gRaw : W → W)
    (hbody : PolyTime body) (hg : PolyTime gRaw)
    (hcount : ∀x src, BinarySource.parse x=some src →
      BinaryTarget.count (body x)=
        2^(BinarySource.compileSource src).triples*max 1 (value (gRaw x))*BinarySource.count x) :
    NPComplete BinaryTarget.language ∧ BinaryMetricSharpPComplete BinaryTarget.count :=
  SectionG.TargetClassificationFromReduction.target_classification
    (reduction_from_count_identity body gRaw hbody hg hcount)

theorem classification_from_theorems_B_C (body gRaw : W → W)
    (hbody : PolyTime body) (hg : PolyTime gRaw)
    (hB : ∀x src, BinarySource.parse x=some src → 0<value (gRaw x))
    (hC : ∀x src, BinarySource.parse x=some src →
      BinaryTarget.count (body x)=
        2^(BinarySource.compileSource src).triples*value (gRaw x)*BinarySource.count x) :
    NPComplete BinaryTarget.language ∧ BinaryMetricSharpPComplete BinaryTarget.count :=
  SectionG.TargetClassificationFromReduction.target_classification
    (reduction_from_theorems_B_C body gRaw hbody hg hB hC)

end ConvexUnfolding.SectionH.Reduction.Programs
