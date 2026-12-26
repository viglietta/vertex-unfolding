module

public import ConvexUnfolding.Nets.Heights.Schedule
public import ConvexUnfolding.Machines.SupportingPlaneProgram
public import ConvexUnfolding.Machines.RegisteredIteration
public import ConvexUnfolding.Machines.RegisteredWordViews
public import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryQuotient

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Registered programs for the schedule and the selection parameters

Natural numbers are binary words read with `BinaryArithmetic.value`; rationals are the `encode` read with `SupportingPlaneProgram.Represents`. Every program is a composition of the
registered framework (`totalOf`, `productOf`, `lessOf`, `quotientWord`, `condWord`, `constWord`,
`pairWith`, `appendWord`, `trim`, `iterateWith`), so every `PolyTime` theorem holds on **all**
input words, unconditionally.

* `scheduleW` on `tuple7 N T H A A0 Cv Cp` outputs `k = FiniteSchedule.squeezePower (withDefaults
  N T H A A0 Cv (some Cp))` (`scheduleW_value`), the `final_squeeze_power` of `build_schedule`.
* `upperW`, `lowerW` (input: `T`), `epsW` (input: `pairWords N T`) represent `rho`, `rl`, `epsilon`
  for `T ≥ 1` (`upperW_represents`, `lowerW_represents`, `epsW_represents`).
* `xiW` (input: any word of length `H`, i.e. `H` in unary) represents `xi = 2^-(2H+12)`
  (`xiW_represents`). `H` must be unary: `2^-(2H+12)` has `2H+13` bits.
* `bitLenP`: the registered `int.bit_length` (`bitLenP_value`).

The binary words of `N`, `T`, `H`, `A`, `A0`, `Cv`, `Cp` are inputs. Their registered computation
from the source word is a matter for other components: `T` and the weights belong to REG, `H` to EXT, and
`A`, `A0`, `Cp`, `Cv` to CON/REG. `N = 3r` is available from `triplesW` (unary `r`) via `lenP`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.ReliefSelection.Programs
open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.SignedRationalNormalization (encode signedValue)
open ConvexUnfolding.SectionF.SignedRationalField (totalOf productOf lessOf totalOf_spec
  productOf_spec lessOf_spec totalOf_polyTime productOf_polyTime lessOf_polyTime total_value
  product_value total_length product_length)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents)
open ConvexUnfolding.SectionB.FiniteSchedule
open ConvexUnfolding.SectionC.DyadicBounds (power power_add)

/-! ### Natural-number combinators -/

/-- Little-endian binary digits of `n`. -/
def natBits (n : Nat) : Word :=
  if h : n=0 then [] else (n%2==1) :: natBits (n/2)
termination_by n
decreasing_by omega

theorem natBits_value (n : Nat) : value (natBits n)=n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [natBits]
    by_cases h : n=0
    · simp [h, value]
    · simp only [h, ↓reduceDIte, value, bit]
      have := ih (n/2) (by omega)
      rw [this]
      by_cases hb : n%2=1
      · simp [hb]; omega
      · have : n%2=0 := by omega
        simp [this]; omega

def cst (n : Nat) : Word → Word := constWord (natBits n)
def addP (f g : Word → Word) : Word → Word := totalOf f g
def mulP (f g : Word → Word) : Word → Word := productOf f g
def divP (f g : Word → Word) (w : Word) : Word := quotientWord (pairWith f g w)
def maxP (f g : Word → Word) : Word → Word := condWord (lessOf f g) g f

theorem cst_value (n : Nat) (w : Word) : value (cst n w)=n := natBits_value n
theorem addP_value (f g : Word → Word) (w : Word) : value (addP f g w)=value (f w)+value (g w) := by
  rw [addP, totalOf_spec, total_value]
theorem mulP_value (f g : Word → Word) (w : Word) : value (mulP f g w)=value (f w)*value (g w) := by
  rw [mulP, productOf_spec, product_value]
theorem divP_value (f g : Word → Word) (w : Word) : value (divP f g w)=value (f w)/value (g w) := by
  simp [divP, pairWith, quotient_value]
theorem maxP_value (f g : Word → Word) (w : Word) :
    value (maxP f g w)=max (value (f w)) (value (g w)) := by
  rw [maxP, condWord_spec, lessOf_spec]
  by_cases h : value (f w)<value (g w)
  · simp [h]; omega
  · simp [h]; omega

theorem cst_polyTime (n : Nat) : PolyTime (cst n) := constWord_polyTime _
theorem addP_polyTime (f g : Word → Word) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (addP f g) :=
  totalOf_polyTime f g hf hg
theorem mulP_polyTime (f g : Word → Word) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (mulP f g) :=
  productOf_polyTime f g hf hg
theorem divP_polyTime (f g : Word → Word) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (divP f g) :=
  polyTime_comp (g:=quotientWord) quotientWord_polyTime (pairWith_polyTime f g hf hg)
theorem maxP_polyTime (f g : Word → Word) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (maxP f g) :=
  condWord_polyTime _ _ _ (lessOf_polyTime f g hf hg) hg hf

/-- `n ↦ n+1`, adding at most two cells. -/
def succW : Word → Word := totalOf (fun w => w) (constWord [true])
theorem succW_value (a : Word) : value (succW a)=value a+1 := by
  rw [succW, totalOf_spec, total_value]; rfl
theorem succW_length (a : Word) : (succW a).length≤a.length+2 := by
  rw [succW, totalOf_spec]
  have := total_length a [true]
  change (SectionF.SignedRationalField.total a [true]).length≤a.length+2
  simp only [List.length_singleton] at this; omega
theorem succW_polyTime : PolyTime succW :=
  totalOf_polyTime _ _ polyTime_id (constWord_polyTime _)

theorem iter_succW_value (n : Nat) (a : Word) : value (iter succW n a)=value a+n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [iter_succ, ih, succW_value]; omega

/-- The length of `f w`, as a binary word. -/
def lenP (f : Word → Word) : Word → Word := iterateWith succW (constWord []) f
theorem lenP_value (f : Word → Word) (w : Word) : value (lenP f w)=(f w).length := by
  rw [lenP, iterateWith, iter_succW_value]; simp [constWord, value]
theorem lenP_polyTime (f : Word → Word) (hf : PolyTime f) : PolyTime (lenP f) :=
  iterateWith_polyTime _ _ _ (iterateWord_polyTime_of_additive succW succW_polyTime 2 succW_length)
    (constWord_polyTime _) hf

theorem canonical_length (w : Word) (hc : Canonical w) : w.length=bitLength (value w) := by
  rcases hc with h | ⟨bs, h⟩
  · subst h; rfl
  · subst h
    have hv : value (bs++[true])=value bs+2^bs.length := by
      rw [value_append]; simp [value, bit]
    have hlt := value_lt_pow_length bs
    have h0 : value (bs++[true])≠0 := by
      rw [hv]; have := Nat.pow_pos (n:=bs.length) (show 0<2 by decide); omega
    unfold bitLength
    simp only [h0, ↓reduceIte, List.length_append, List.length_singleton]
    have h1 : bs.length≤(value (bs++[true])).log2 := (Nat.le_log2 h0).mpr (by rw [hv]; omega)
    have h2 : (value (bs++[true])).log2<bs.length+1 := (Nat.log2_lt h0).mpr (by
      rw [hv, Nat.pow_succ]; omega)
    omega

/-- Python `int.bit_length` of `value (f w)`, as a binary word. -/
def bitLenP (f : Word → Word) : Word → Word := lenP (fun w => trim (f w))
theorem bitLenP_value (f : Word → Word) (w : Word) : value (bitLenP f w)=bitLength (value (f w)) := by
  rw [bitLenP, lenP_value, canonical_length _ (trim_canonical _), trim_value]
theorem bitLenP_polyTime (f : Word → Word) (hf : PolyTime f) : PolyTime (bitLenP f) :=
  lenP_polyTime _ (polyTime_comp (g:=trim) trim_polyTime hf)

/-- `ceilDiv a b = (a+b-1)/b` for a constant `b ≥ 1`. -/
def ceilP (f : Word → Word) (b : Nat) : Word → Word := divP (addP f (cst (b-1))) (cst b)
theorem ceilP_value (f : Word → Word) (b : Nat) (hb : 1≤b) (w : Word) :
    value (ceilP f b w)=ceilDiv (value (f w)) b := by
  rw [ceilP, divP_value, addP_value, cst_value, cst_value, ceilDiv]
  congr 1; omega
theorem ceilP_polyTime (f : Word → Word) (b : Nat) (hf : PolyTime f) : PolyTime (ceilP f b) :=
  divP_polyTime _ _ (addP_polyTime _ _ hf (cst_polyTime _)) (cst_polyTime _)

/-! ### The schedule program -/

/-- The input record of `build_schedule`. -/
def tuple7 (N T H A A0 Cv Cp : Word) : Word :=
  pairWords N (pairWords T (pairWords H (pairWords A (pairWords A0 (pairWords Cv Cp)))))

def pN : Word → Word := firstWord
def pT : Word → Word := firstWord ∘ secondWord
def pH : Word → Word := firstWord ∘ secondWord ∘ secondWord
def pA : Word → Word := firstWord ∘ secondWord ∘ secondWord ∘ secondWord
def pA0 : Word → Word := firstWord ∘ secondWord ∘ secondWord ∘ secondWord ∘ secondWord
def pCv : Word → Word :=
  firstWord ∘ secondWord ∘ secondWord ∘ secondWord ∘ secondWord ∘ secondWord
def pCp : Word → Word :=
  secondWord ∘ secondWord ∘ secondWord ∘ secondWord ∘ secondWord ∘ secondWord

theorem s2 : PolyTime secondWord := secondWord_polyTime
theorem f1 : PolyTime firstWord := firstWord_polyTime
theorem pN_polyTime : PolyTime pN := f1
theorem pT_polyTime : PolyTime pT := PolyTime.comp f1 s2
theorem pH_polyTime : PolyTime pH := PolyTime.comp f1 (PolyTime.comp s2 s2)
theorem pA_polyTime : PolyTime pA := PolyTime.comp f1 (PolyTime.comp s2 (PolyTime.comp s2 s2))
theorem pA0_polyTime : PolyTime pA0 :=
  PolyTime.comp f1 (PolyTime.comp s2 (PolyTime.comp s2 (PolyTime.comp s2 s2)))
theorem pCv_polyTime : PolyTime pCv :=
  PolyTime.comp f1 (PolyTime.comp s2 (PolyTime.comp s2 (PolyTime.comp s2 (PolyTime.comp s2 s2))))
theorem pCp_polyTime : PolyTime pCp :=
  PolyTime.comp s2 (PolyTime.comp s2 (PolyTime.comp s2 (PolyTime.comp s2 (PolyTime.comp s2 s2))))

/-- `L = compressionBits H = H + 272 (2H+12) + 1 + 64`. -/
def compW : Word → Word := addP (addP pH (mulP (cst 272) (addP (mulP (cst 2) pH) (cst 12)))) (cst 65)
/-- `J = rowGapExponent H`. -/
def gapW : Word → Word := addP (addP pH (mulP (cst 272) (addP (mulP (cst 2) pH) (cst 12)))) (cst 1)
def lnW : Word → Word := bitLenP pN
def ltW : Word → Word := bitLenP pT
def lfW : Word → Word := bitLenP (addP (cst 1799) (mulP (cst 2) pN))
/-- `db = max(917+LN+LT+L, 3 Cp)`. -/
def dbW : Word → Word := maxP (addP (addP (addP (cst 917) lnW) ltW) compW) (mulP (cst 3) pCp)
def refW : Word → Word :=
  addP (addP (addP (addP (cst (65550+917)) (mulP (cst 4) lnW)) (mulP (cst 2) ltW))
    (mulP (cst 8) compW)) (cst 2)
def rootW : Word → Word := ceilP (addP (addP gapW (cst 91)) (mulP (cst 4) lnW)) 2
def virtW : Word → Word :=
  ceilP (addP (addP (addP (addP gapW pH) (cst (2*917+20))) (cst 91)) (mulP (cst 4) lnW)) 2
def guardW : Word → Word :=
  addP (addP (addP (cst 65550) (mulP (cst 16) (addP (mulP (cst 16) pCv) (cst 16))))
    (mulP (cst 40) pCv)) ltW
def domW : Word → Word := ceilP pA0 2
def neighW : Word → Word := ceilP (addP (addP pA (cst 24)) (mulP (cst 4) dbW)) 4
def gammaW : Word → Word := addP (addP (cst 2400) (mulP (cst 4) compW)) (cst 2)
def ellW : Word → Word := addP (addP (cst 100) (mulP (cst 4) lfW)) (mulP (cst 10) dbW)
def detW : Word → Word :=
  ceilP (addP (addP (addP (addP (addP pA ellW) gammaW) (cst 1)) lnW) (mulP (cst 2) ltW)) 2
def suppW : Word → Word := ceilP (addP (addP pA (mulP (cst 12) pCv)) (cst 21)) 3

/-- The registered `final_squeeze_power`. -/
def scheduleW : Word → Word :=
  maxP refW (maxP rootW (maxP virtW (maxP guardW (maxP domW (maxP neighW (maxP detW suppW))))))

theorem scheduleW_polyTime : PolyTime scheduleW := by
  have c := cst_polyTime
  have a := addP_polyTime
  have m := mulP_polyTime
  have hcomp : PolyTime compW := a _ _ (a _ _ pH_polyTime (m _ _ (c _) (a _ _ (m _ _ (c _) pH_polyTime)
    (c _)))) (c _)
  have hgap : PolyTime gapW := a _ _ (a _ _ pH_polyTime (m _ _ (c _) (a _ _ (m _ _ (c _) pH_polyTime)
    (c _)))) (c _)
  have hln : PolyTime lnW := bitLenP_polyTime _ pN_polyTime
  have hlt : PolyTime ltW := bitLenP_polyTime _ pT_polyTime
  have hlf : PolyTime lfW := bitLenP_polyTime _ (a _ _ (c _) (m _ _ (c _) pN_polyTime))
  have hdb : PolyTime dbW := maxP_polyTime _ _ (a _ _ (a _ _ (a _ _ (c _) hln) hlt) hcomp)
    (m _ _ (c _) pCp_polyTime)
  have href : PolyTime refW := a _ _ (a _ _ (a _ _ (a _ _ (c _) (m _ _ (c _) hln)) (m _ _ (c _) hlt))
    (m _ _ (c _) hcomp)) (c _)
  have hroot : PolyTime rootW := ceilP_polyTime _ _ (a _ _ (a _ _ hgap (c _)) (m _ _ (c _) hln))
  have hvirt : PolyTime virtW := ceilP_polyTime _ _ (a _ _ (a _ _ (a _ _ (a _ _ hgap pH_polyTime)
    (c _)) (c _)) (m _ _ (c _) hln))
  have hguard : PolyTime guardW := a _ _ (a _ _ (a _ _ (c _) (m _ _ (c _) (a _ _ (m _ _ (c _)
    pCv_polyTime) (c _)))) (m _ _ (c _) pCv_polyTime)) hlt
  have hdom : PolyTime domW := ceilP_polyTime _ _ pA0_polyTime
  have hneigh : PolyTime neighW := ceilP_polyTime _ _ (a _ _ (a _ _ pA_polyTime (c _)) (m _ _ (c _) hdb))
  have hgamma : PolyTime gammaW := a _ _ (a _ _ (c _) (m _ _ (c _) hcomp)) (c _)
  have hell : PolyTime ellW := a _ _ (a _ _ (c _) (m _ _ (c _) hlf)) (m _ _ (c _) hdb)
  have hdet : PolyTime detW := ceilP_polyTime _ _ (a _ _ (a _ _ (a _ _ (a _ _ (a _ _ pA_polyTime hell)
    hgamma) (c _)) hln) (m _ _ (c _) hlt))
  have hsupp : PolyTime suppW := ceilP_polyTime _ _ (a _ _ (a _ _ pA_polyTime (m _ _ (c _)
    pCv_polyTime)) (c _))
  have x := maxP_polyTime
  exact x _ _ href (x _ _ hroot (x _ _ hvirt (x _ _ hguard (x _ _ hdom (x _ _ hneigh
    (x _ _ hdet hsupp))))))

/-- **Spec of `scheduleW`**: it computes `final_squeeze_power` of the actual `build_schedule` call. -/
theorem scheduleW_value (N T H A A0 Cv Cp : Word) :
    value (scheduleW (tuple7 N T H A A0 Cv Cp))=
      squeezePower (withDefaults (value N) (value T) (value H) (value A) (value A0) (value Cv)
        (some (value Cp))) := by
  simp only [scheduleW, refW, rootW, virtW, guardW, domW, neighW, detW, suppW, gammaW, ellW, dbW,
    lnW, ltW, lfW, compW, gapW, maxP_value, addP_value, mulP_value, cst_value,
    ceilP_value _ _ (show 1≤2 by decide), ceilP_value _ _ (show 1≤3 by decide),
    ceilP_value _ _ (show 1≤4 by decide), bitLenP_value, tuple7, pN, pT, pH, pA, pA0, pCv, pCp,
    Function.comp_apply, firstWord_pair, secondWord_pair]
  unfold squeezePower referenceRequirement rootRequirement virtualRequirement guardRequirement
    domainRequirement neighborhoodRequirement determinantRequirement supportRequirement
    determinantBits gammaExponent denominatorBits withDefaults virtualGapExponent rowGapExponent
    compressionBits reliefExponent
  dsimp only
  congr 1 <;> (try congr 1) <;> omega

/-! ### The rational selection parameters -/

/-- A nonnegative rational with numerator and denominator programs. -/
def encW (n d : Word → Word) (w : Word) : Word := encode false (n w) (d w)

theorem encW_polyTime (n d : Word → Word) (hn : PolyTime n) (hd : PolyTime d) : PolyTime (encW n d) :=
  polyTime_congr (fun _ => rfl)
    (pairWith_polyTime _ _ (constWord_polyTime [false]) (pairWith_polyTime n d hn hd))

theorem encW_represents (n d : Word → Word) (w : Word) (q : Rat) (hd : 0<value (d w))
    (hq : (value (n w):Rat)/(value (d w):Rat)=q) : Represents (encW n d w) q := by
  refine ⟨false, n w, d w, rfl, hd, ?_⟩
  rw [← hq]
  simp only [signedValue, Bool.false_eq_true, ↓reduceIte, Rat.mkRat_eq_div]
  rfl

theorem pos_pow_mul (k t : Nat) (ht : 0<t) : 0<2^k*t := Nat.mul_pos (Nat.two_pow_pos k) ht

/-- `1/(2^k t)` from the binary word of `t` (generic exponent `k`). -/
def powDenW (k : Nat) : Word → Word := encW (cst 1) (mulP (cst (2^k)) (fun w => w))
theorem powDenW_polyTime (k : Nat) : PolyTime (powDenW k) :=
  encW_polyTime _ _ (cst_polyTime _) (mulP_polyTime _ _ (cst_polyTime _) polyTime_id)
theorem powDenW_represents (k : Nat) (t : Word) (ht : 1≤value t) :
    Represents (powDenW k t) (1/(power k*(value t:Rat))) := by
  apply encW_represents
  · rw [mulP_value, cst_value]; exact pos_pow_mul k (value t) ht
  · rw [mulP_value, cst_value, cst_value]
    unfold power
    push_cast; rfl

theorem div_power_shift (a b : Nat) (T : Rat) : 1/(power a*T)/power b=1/(power (a+b)*T) := by
  rw [power_add]
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]
  grind

/-- `rho = 1/(2^768 T)` from the binary word of `T`. -/
def upperW : Word → Word := powDenW 768
/-- `rl = rho/2^32 = 1/(2^800 T)`. -/
def lowerW : Word → Word := powDenW 800
theorem upperW_polyTime : PolyTime upperW := powDenW_polyTime 768
theorem lowerW_polyTime : PolyTime lowerW := powDenW_polyTime 800
theorem upperW_represents (t : Word) (ht : 1≤value t) :
    Represents (upperW t) (upperRelief (value t)) := powDenW_represents 768 t ht
theorem lowerW_represents (t : Word) (ht : 1≤value t) :
    Represents (lowerW t) (lowerRelief (value t)) := by
  have h := powDenW_represents 800 t ht
  unfold lowerRelief upperRelief
  rw [div_power_shift 768 32]
  exact h

def pow4P (f : Word → Word) : Word → Word := mulP (mulP f f) (mulP f f)
theorem pow4P_value (f : Word → Word) (w : Word) : value (pow4P f w)=value (f w)^4 := by
  simp only [pow4P, mulP_value]; rw [show 4=2+2 from rfl, Nat.pow_add, Nat.pow_two]
theorem pow4P_polyTime (f : Word → Word) (hf : PolyTime f) : PolyTime (pow4P f) :=
  mulP_polyTime _ _ (mulP_polyTime _ _ hf hf) (mulP_polyTime _ _ hf hf)

/-- `1/(2^k (N+1)^4 T^4)` from `pairWords N T` (generic `k`). -/
def epsDenW (k : Nat) : Word → Word :=
  encW (cst 1) (mulP (cst (2^k)) (mulP (pow4P (addP firstWord (cst 1))) (pow4P secondWord)))
theorem epsDenW_polyTime (k : Nat) : PolyTime (epsDenW k) :=
  encW_polyTime _ _ (cst_polyTime _) (mulP_polyTime _ _ (cst_polyTime _) (mulP_polyTime _ _
    (pow4P_polyTime _ (addP_polyTime _ _ firstWord_polyTime (cst_polyTime _)))
    (pow4P_polyTime _ secondWord_polyTime)))
theorem epsDenW_represents (k : Nat) (n t : Word) (ht : 1≤value t) :
    Represents (epsDenW k (pairWords n t))
      (1/(power k*((((value n)+1)^4*(value t)^4 : Nat):Rat))) := by
  apply encW_represents
  · simp only [mulP_value, cst_value, pow4P_value, addP_value, firstWord_pair, secondWord_pair]
    exact pos_pow_mul k _ (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos ht))
  · simp only [mulP_value, cst_value, pow4P_value, addP_value, firstWord_pair, secondWord_pair]
    unfold power
    push_cast; rfl

/-- `epsilon = 1/(2^100000 (N+1)^4 T^4)` from `pairWords N T`. -/
def epsW : Word → Word := epsDenW 100000
theorem epsW_polyTime : PolyTime epsW := epsDenW_polyTime 100000
theorem epsW_represents (n t : Word) (ht : 1≤value t) :
    Represents (epsW (pairWords n t)) (reliefEpsilon (value n) (value t)) :=
  epsDenW_represents 100000 n t ht

/-- `a ↦ false :: a` (doubling). -/
def consFalse : Word → Word := fun a => appendWord (pairWith (constWord [false]) (fun w => w) a)
theorem consFalse_eq (a : Word) : consFalse a=false :: a := by
  simp [consFalse, pairWith, constWord]
theorem consFalse_polyTime : PolyTime consFalse :=
  polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime _ _ (constWord_polyTime _) polyTime_id)
theorem iter_consFalse_value (n : Nat) (a : Word) : value (iter consFalse n a)=2^n*value a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [iter_succ, ih, consFalse_eq]; simp only [value, bit, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.pow_succ, Nat.zero_add, Nat.mul_assoc]

/-- `2^(|f w|)` as a binary word. -/
def pow2P (f : Word → Word) : Word → Word := iterateWith consFalse (constWord [true]) f
theorem pow2P_value (f : Word → Word) (w : Word) : value (pow2P f w)=2^(f w).length := by
  rw [pow2P, iterateWith, iter_consFalse_value]; simp [constWord, value, bit]
theorem pow2P_polyTime (f : Word → Word) (hf : PolyTime f) : PolyTime (pow2P f) :=
  iterateWith_polyTime _ _ _ (iterateWord_polyTime_of_additive consFalse consFalse_polyTime 1
    (fun a => by rw [consFalse_eq]; simp)) (constWord_polyTime _) hf

/-- The unary counter `h ++ h ++ 0^12`, of length `2H+12`. -/
def xiCount : Word → Word :=
  fun w => appendWord (pairWith (fun w => w)
    (fun w => appendWord (pairWith (fun w => w) (constWord (List.replicate 12 false)) w)) w)
theorem xiCount_length (h : Word) : (xiCount h).length=2*h.length+12 := by
  simp [xiCount, pairWith, constWord]; omega
theorem xiCount_polyTime : PolyTime xiCount :=
  polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime _ _ polyTime_id
    (polyTime_comp (g:=appendWord) appendWord_polyTime
      (pairWith_polyTime _ _ polyTime_id (constWord_polyTime _))))

/-- `xi = 2^-(2H+12)` from a word of length `H` (unary `H`). -/
def xiW : Word → Word := encW (cst 1) (pow2P xiCount)
theorem xiW_polyTime : PolyTime xiW :=
  encW_polyTime _ _ (cst_polyTime _) (pow2P_polyTime _ xiCount_polyTime)
theorem xiW_represents (h : Word) : Represents (xiW h) (reliefParameter h.length) := by
  apply encW_represents
  · rw [pow2P_value]; exact Nat.pow_pos (by decide)
  · rw [pow2P_value, cst_value, xiCount_length]
    unfold reliefParameter reliefExponent power
    push_cast; rfl

/-- `N = 3 |r|` from a unary word (e.g. -/
def threeTimesLen (f : Word → Word) : Word → Word := mulP (cst 3) (lenP f)
theorem threeTimesLen_value (f : Word → Word) (w : Word) :
    value (threeTimesLen f w)=3*(f w).length := by
  rw [threeTimesLen, mulP_value, cst_value, lenP_value]
theorem threeTimesLen_polyTime (f : Word → Word) (hf : PolyTime f) : PolyTime (threeTimesLen f) :=
  mulP_polyTime _ _ (cst_polyTime _) (lenP_polyTime _ hf)

end ConvexUnfolding.SectionI.ReliefSelection.Programs
