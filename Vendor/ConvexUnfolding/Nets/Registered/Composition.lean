module

public import ConvexUnfolding.Nets.Registered.EncodeW
public import ConvexUnfolding.Nets.Assembly.SourceShape

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Generic composition of the registered constructor `bodyW`

Module `ConvexUnfolding.Nets.Registered.Composition`.

The constructor is assembled as
`bodyWOf c d heightW coreW x = encW (coreW (pairWords x' (unary H)))`, where
`x' = sanitizeW x` (malformed words replaced by one fixed valid source word),
`unary H = heightUnaryW c d heightW x'` is the coefficient height in **unary**, clamped at
`c*|x'|+d` (the clamp makes the stage polynomial on every input, because later stages use
`H` as an exponent: `L = compressionBits H`, `ξ = 2^-(2H+12)`, `k = squeezePower …`), and `encW`
is the registered CUN-v1 encoder of `ConvexUnfolding.Nets.Registered.EncodeW`.

Proved here, with `heightW` and `coreW` arbitrary (to be instantiated with `Ext.heightW`
and the registered physical-body program):
* `sanitizeW_polyTime`, `sanitizeW_valid` (identity on valid words), `sanitizeW_parse`
  (always a valid word);
* `budgetW c d x = replicate (c*|x|+d) true`, registered;
* `unaryClampW (pairWords h B) = replicate (min (value h) |B|) true`, registered;
* `bodyWOf_polyTime : PolyTime heightW → PolyTime coreW → PolyTime (bodyWOf c d heightW coreW)`;
* `bodyWOf_meaning`: if `value (heightW x) = H x` and `H x ≤ c*|x|+d` on valid words, and
  `coreW (pairWords x (replicate (H x) true))` represents `body H x` on valid words, then
  `Interface.BodyMeaning (bodyWOf c d heightW coreW) encodeData (fun x => (body H x).data)`.
* `bodyWOf_contract`: the same with `body := Con.physicalBody`-shaped arguments and
  `Interface.EncodeSpec`, i.e. everything REG owes to `reduction_from_contract` except the
  core program.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.SignedRationalField (lessOf lessOf_spec lessOf_polyTime)

/-! ## Sanitizing malformed inputs -/

/-- The empty CNS source (no variables, no clauses). -/
def sourceZero : BinarySource.Source := ⟨0,[]⟩

/-- Its CNS-v1 word: the fixed valid replacement for malformed inputs. -/
def wordZero : W := BinarySource.encode sourceZero

theorem wordZero_parse : BinarySource.parse wordZero=some sourceZero :=
  BinarySource.parse_encode sourceZero (by intro c hc; simp [sourceZero] at hc)

/-- Valid words are kept, malformed words become `wordZero`. -/
def sanitizeW : W → W :=
  condWord SectionH.Reduction.SourceShape.sourceTag (fun w => w) (constWord wordZero)

theorem sanitizeW_polyTime : PolyTime sanitizeW :=
  condWord_polyTime _ _ _ SectionH.Reduction.SourceShape.sourceTag_polyTime polyTime_id
    (constWord_polyTime _)

theorem sanitizeW_spec (x : W) :
    sanitizeW x=if (BinarySource.parse x).isSome then x else wordZero := by
  simp [sanitizeW,condWord_spec,SectionH.Reduction.SourceShape.sourceTag_spec,constWord]

theorem sanitizeW_valid {x : W} {src : BinarySource.Source} (h : BinarySource.parse x=some src) :
    sanitizeW x=x := by
  simp [sanitizeW_spec,h]

theorem sanitizeW_parse (x : W) : ∃src, BinarySource.parse (sanitizeW x)=some src := by
  rw [sanitizeW_spec]
  cases h : BinarySource.parse x with
  | none => exact ⟨sourceZero,by simpa using wordZero_parse⟩
  | some src => exact ⟨src,by simpa using h⟩

/-! ## Unary budget `c*|x|+d` -/

/-- `budgetW c d x = replicate (c*|x|+d) true`. -/
def budgetW : Nat → Nat → W → W
  | 0,d => constWord (List.replicate d true)
  | c+1,d => fun x => appendWord (pairWith (shiftW (fun _ => true)) (budgetW c d) x)

theorem budgetW_spec (c d : Nat) (x : W) : budgetW c d x=List.replicate (c*x.length+d) true := by
  induction c with
  | zero => simp [budgetW,constWord]
  | succ c ih =>
    simp only [budgetW,pairWith,appendWord_pair,shiftW_spec,ih,List.map_const',List.reverse_replicate]
    rw [List.replicate_append_replicate]
    congr 1
    rw [Nat.succ_mul]; omega

theorem budgetW_polyTime (c d : Nat) : PolyTime (budgetW c d) := by
  induction c with
  | zero => exact constWord_polyTime _
  | succ c ih =>
    exact polyTime_comp (g:=appendWord) appendWord_polyTime
      (pairWith_polyTime _ _ (shiftW_polyTime _) ih)

/-! ## Binary to unary with a clamp -/

/-- One round: if the binary first field is positive, decrement it and push `true`
onto the second field. -/
def clampStep : W → W :=
  condWord (lessOf (constWord []) firstWord)
    (pairWith (fun a => decW (firstWord a))
      (fun a => appendWord (pairWith (constWord [true]) secondWord a)))
    (fun a => a)

theorem clampStep_polyTime : PolyTime clampStep :=
  condWord_polyTime _ _ _ (lessOf_polyTime _ _ (constWord_polyTime _) firstWord_polyTime)
    (pairWith_polyTime _ _ (polyTime_comp (g:=decW) decW_polyTime firstWord_polyTime)
      (polyTime_comp (g:=appendWord) appendWord_polyTime
        (pairWith_polyTime _ _ (constWord_polyTime _) secondWord_polyTime)))
    polyTime_id

theorem clampStep_length (a : W) : (clampStep a).length≤a.length+4 := by
  have hs := pairShape a
  have hd := decW_length (firstWord a)
  simp only [clampStep,condWord_spec,lessOf_spec,constWord,pairWith,appendWord_pair]
  split
  · simp only [pairWords,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil]
    omega
  · omega

theorem clampStep_pos (h acc : W) (hp : 0<value h) :
    clampStep (pairWords h acc)=pairWords (decW h) (true::acc) := by
  simp [clampStep,condWord_spec,lessOf_spec,constWord,pairWith,hp,value]

theorem clampStep_zero (h acc : W) (hz : value h=0) : clampStep (pairWords h acc)=pairWords h acc := by
  simp [clampStep,condWord_spec,lessOf_spec,constWord,pairWith,hz,value]

theorem iter_clampStep : ∀(k : Nat) (h acc : W), ∃h' : W,
    iter clampStep k (pairWords h acc)=pairWords h' (List.replicate (min (value h) k) true++acc) := by
  intro k
  induction k with
  | zero => intro h acc; exact ⟨h,by simp⟩
  | succ k ih =>
    intro h acc
    by_cases hp : 0<value h
    · rw [iter_succ,clampStep_pos h acc hp]
      obtain ⟨h',e⟩ := ih (decW h) (true::acc)
      refine ⟨h',?_⟩
      rw [e,decW_value]
      have hm : min (value h) (k+1)=min (value h-1) k+1 := by omega
      rw [hm,List.replicate_succ']
      simp
    · have hz : value h=0 := by omega
      have hfix : ∀j, iter clampStep j (pairWords h acc)=pairWords h acc := by
        intro j
        induction j with
        | zero => rfl
        | succ j ihj => rw [iter_succ,clampStep_zero h acc hz,ihj]
      exact ⟨h,by rw [hfix,hz]; simp⟩

/-- `unaryClampW (pairWords h B) = replicate (min (value h) |B|) true`. -/
def unaryClampW (w : W) : W :=
  secondWord (iterateWith clampStep (pairWith firstWord (constWord [])) secondWord w)

theorem unaryClampW_spec (h B : W) :
    unaryClampW (pairWords h B)=List.replicate (min (value h) B.length) true := by
  obtain ⟨h',e⟩ := iter_clampStep B.length h []
  simp [unaryClampW,iterateWith,pairWith,constWord,e]

theorem unaryClampW_polyTime : PolyTime unaryClampW :=
  polyTime_comp (g:=secondWord) secondWord_polyTime
    (iterateWith_polyTime _ _ _
      (iterateWord_polyTime_of_additive _ clampStep_polyTime 4 clampStep_length)
      (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime _)) secondWord_polyTime)

/-- The coefficient height in unary, clamped at `c*|x|+d`. -/
def heightUnaryW (c d : Nat) (heightW : W → W) (x : W) : W :=
  unaryClampW (pairWith heightW (budgetW c d) x)

theorem heightUnaryW_polyTime (c d : Nat) (heightW : W → W) (hh : PolyTime heightW) :
    PolyTime (heightUnaryW c d heightW) :=
  polyTime_comp (g:=unaryClampW) unaryClampW_polyTime (pairWith_polyTime _ _ hh (budgetW_polyTime c d))

theorem heightUnaryW_spec (c d : Nat) (heightW : W → W) (x : W) (H : Nat)
    (hv : value (heightW x)=H) (hb : H≤c*x.length+d) :
    heightUnaryW c d heightW x=List.replicate H true := by
  simp only [heightUnaryW,pairWith,unaryClampW_spec,budgetW_spec,List.length_replicate,hv]
  congr 1; omega

/-! ## The generic constructor -/

/-- The registered constructor, generic in the height program and the core program. -/
def bodyWOf (c d : Nat) (heightW coreW : W → W) (x : W) : W :=
  encW (coreW (pairWith (fun x => x) (heightUnaryW c d heightW) (sanitizeW x)))

theorem bodyWOf_polyTime (c d : Nat) (heightW coreW : W → W) (hh : PolyTime heightW)
    (hc : PolyTime coreW) : PolyTime (bodyWOf c d heightW coreW) :=
  polyTime_comp (g:=encW) encW_polyTime
    (polyTime_comp (g:=coreW) hc
      (polyTime_comp (g:=pairWith (fun x => x) (heightUnaryW c d heightW))
        (pairWith_polyTime _ _ polyTime_id (heightUnaryW_polyTime c d heightW hh)) sanitizeW_polyTime))

theorem bodyWOf_valid (c d : Nat) (heightW coreW : W → W) (H : W → Nat) {x : W}
    {src : BinarySource.Source} (h : BinarySource.parse x=some src)
    (hv : value (heightW x)=H x) (hb : H x≤c*x.length+d) :
    bodyWOf c d heightW coreW x=encW (coreW (pairWords x (List.replicate (H x) true))) := by
  simp only [bodyWOf,pairWith,sanitizeW_valid h,heightUnaryW_spec c d heightW x (H x) hv hb]

/-- **Generic meaning of the constructor.** -/
theorem bodyWOf_meaning (c d : Nat) (heightW coreW : W → W) (H : W → Nat)
    (body : (W → Nat) → W → PhysicalBody)
    (hv : ∀x src, BinarySource.parse x=some src → value (heightW x)=H x)
    (hb : ∀x src, BinarySource.parse x=some src → H x≤c*x.length+d)
    (hcore : ∀x src, BinarySource.parse x=some src →
      RepresentsBody (coreW (pairWords x (List.replicate (H x) true))) (body H x)) :
    BodyMeaning (bodyWOf c d heightW coreW) encodeData (fun x => (body H x).data) := by
  intro x src h
  rw [bodyWOf_valid c d heightW coreW H h (hv x src h) (hb x src h)]
  exact encW_spec (hcore x src h)

/-- **What REG delivers to `reduction_from_contract`, modulo the core program.**
For any height program with the `Ext` value/bound properties and any polynomial-time core
program representing `body H x` on valid words, the generic constructor satisfies the three
REG obligations `PolyTime bodyW`, `EncodeSpec encodeData`, `BodyMeaning bodyW encodeData bodyData`
with `bodyData x = (body H x).data` (Interface: `Con.bodyData H x = (Con.physicalBody H x).data`). -/
theorem bodyWOf_contract (c d : Nat) (heightW coreW : W → W) (H : W → Nat)
    (body : (W → Nat) → W → PhysicalBody)
    (hh : PolyTime heightW) (hc : PolyTime coreW)
    (hv : ∀x src, BinarySource.parse x=some src → value (heightW x)=H x)
    (hb : ∀x, H x≤c*x.length+d)
    (hcore : ∀x src, BinarySource.parse x=some src →
      RepresentsBody (coreW (pairWords x (List.replicate (H x) true))) (body H x)) :
    PolyTime (bodyWOf c d heightW coreW) ∧ EncodeSpec encodeData ∧
      BodyMeaning (bodyWOf c d heightW coreW) encodeData (fun x => (body H x).data) :=
  ⟨bodyWOf_polyTime c d heightW coreW hh hc,encodeData_spec,
    bodyWOf_meaning c d heightW coreW H body hv (fun x _ _ => hb x) hcore⟩

end ConvexUnfolding.SectionI.Reg
