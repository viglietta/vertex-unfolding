module

public import ConvexUnfolding.Nets.Registered.CpCv

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered annotation arithmetic

Module `ConvexUnfolding.Nets.Registered.AnnW`, namespace `ConvexUnfolding.SectionI.Reg2`.

Canonical word of an inherited `SectionC.AnalyticCircuit.Annotation`:
`annW a = (ratWord value, ratWord slope, optW maj.value, optW maj.first, optW maj.second, natBits domain)`
(nested `pairWords`, `optW none = [false]`, `optW (some k) = true :: natBits k`).

Proved, each exactly and for **every** annotation (no hypothesis), with all-input `PolyTime`:
* `annConstW_spec : Represents r q → annConstW r = annW (Annotation.constant q)`;
* `annParamW` is the constant `annW Annotation.parameter`;
* `annNegW_spec`, `annAddW_spec`, `annMulW_spec`, `annInvW_spec`:
  `annNegW (annW a) = annW a.neg`, `annAddW (pairWords (annW a) (annW b)) = annW (a.add b)`,
  `annMulW … = annW (a.mul b)`, `annInvW (annW a) = annW a.inv` (the inherited operations, including
  the exact exponent arithmetic `eprod`, `esum`, `esum3`, `magnitudeExponent`, `reciprocalExponent`);
* `signDomW_spec : value (signDomW (annW a)) = signDomain a`,
  `secondExpW_spec : value (secondExpW (annW a)) = secondExponent a`, `domW_spec`;
* `annW_length : (annW a).length ≤ 4*annSize a + 27`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg2

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.SignedRationalNormalization (encode)
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionE.RegisteredWordViews (headWord headWord_spec headWord_polyTime tailWord
  tailWord_polyTime)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold (nonemptyWord nonemptyWord_spec nonemptyWord_polyTime)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents)
open ConvexUnfolding.SectionF.SignedRationalField (ratNeg ratAdd ratMul ratNeg_polyTime ratAdd_polyTime
  ratMul_polyTime totalOf totalOf_spec totalOf_polyTime total_value productOf productOf_spec productOf_polyTime
  product_value differenceOf differenceOf_spec differenceOf_polyTime)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)
open ConvexUnfolding.SectionC.AnalyticCircuit (Annotation Majorants signDomain)
open ConvexUnfolding.SectionC.DyadicBounds (eprod esum esum3 magnitudeExponent reciprocalExponent)
open ConvexUnfolding.SectionI.Reg (natBits natBits_value ratWord ratWord_represents represents_neg
  represents_invTotal ratInvTotalW ratInvTotalW_polyTime ratSize succW)
open ConvexUnfolding.SectionI.Reg4 (normW normW_polyTime normW_ratWord natBits_of_canonical ratWord_length)

/-! ## Canonical rationals -/

def qNeg : W → W := fun x => normW (ratNeg x)
def qAdd : W → W := fun w => normW (ratAdd w)
def qMul : W → W := fun w => normW (ratMul w)
def qInv : W → W := fun x => normW (ratInvTotalW x)

theorem qNeg_spec (q : Rat) : qNeg (ratWord q)=ratWord (-q) := normW_ratWord (represents_neg (ratWord_represents q))
theorem qAdd_spec (p q : Rat) : qAdd (pairWords (ratWord p) (ratWord q))=ratWord (p+q) :=
  normW_ratWord (Represents.add (ratWord_represents p) (ratWord_represents q))
theorem qMul_spec (p q : Rat) : qMul (pairWords (ratWord p) (ratWord q))=ratWord (p*q) :=
  normW_ratWord (Represents.mul (ratWord_represents p) (ratWord_represents q))
theorem qInv_spec (q : Rat) : qInv (ratWord q)=ratWord (1/q) := normW_ratWord (represents_invTotal (ratWord_represents q))

theorem qNeg_polyTime : PolyTime qNeg := polyTime_comp (g:=normW) normW_polyTime ratNeg_polyTime
theorem qAdd_polyTime : PolyTime qAdd := polyTime_comp (g:=normW) normW_polyTime ratAdd_polyTime
theorem qMul_polyTime : PolyTime qMul := polyTime_comp (g:=normW) normW_polyTime ratMul_polyTime
theorem qInv_polyTime : PolyTime qInv := polyTime_comp (g:=normW) normW_polyTime ratInvTotalW_polyTime

/-! ## Canonical naturals -/

theorem canon_eq {t : W} (hc : Canonical t) {n : Nat} (hv : value t=n) : t=natBits n := by
  rw [← hv,natBits_of_canonical t hc]

theorem trim_natBits (w : W) (n : Nat) (h : value w=n) : trim w=natBits n :=
  canon_eq (trim_canonical w) (by rw [trim_value]; exact h)

theorem natBits_eq_nil (n : Nat) : natBits n=[] ↔ n=0 := by
  constructor
  · intro h; have := natBits_value n; rw [h] at this; simpa [value] using this.symm
  · intro h; subst h; exact Reg4.natBits_zero

theorem product_eq (a b : W) : SectionF.SignedRationalField.product a b=natBits (value a*value b) :=
  canon_eq (trim_canonical _) (product_value a b)

theorem total_eq (a b : W) : SectionF.SignedRationalField.total a b=natBits (value a+value b) :=
  trim_natBits _ _ (add_value a b)

/-! ## Optional exponents -/

def optW : Option Nat → W
  | none => [false]
  | some k => true::natBits k

theorem optW_head (o : Option Nat) : headWord (optW o)=[o.isSome] := by
  cases o <;> simp [optW,headWord_spec]
theorem optW_tail (k : Nat) : tailWord (optW (some k))=natBits k := rfl

/-- Prefix `true`. -/
def consT (h : W → W) : W → W := fun w => appendWord (pairWith (constWord [true]) h w)
theorem consT_eq (h : W → W) (w : W) : consT h w=true::h w := by simp [consT,pairWith,constWord]
theorem consT_polyTime {h : W → W} (hh : PolyTime h) : PolyTime (consT h) :=
  polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime _ _ (constWord_polyTime _) hh)

def hA : W → W := fun w => headWord (firstWord w)
def hB : W → W := fun w => headWord (secondWord w)
def tA : W → W := fun w => tailWord (firstWord w)
def tB : W → W := fun w => tailWord (secondWord w)
theorem hA_polyTime : PolyTime hA := polyTime_comp (g:=headWord) headWord_polyTime firstWord_polyTime
theorem hB_polyTime : PolyTime hB := polyTime_comp (g:=headWord) headWord_polyTime secondWord_polyTime
theorem tA_polyTime : PolyTime tA := polyTime_comp (g:=tailWord) tailWord_polyTime firstWord_polyTime
theorem tB_polyTime : PolyTime tB := polyTime_comp (g:=tailWord) tailWord_polyTime secondWord_polyTime

/-- Registered `eprod` on `pairWords (optW a) (optW b)`. -/
def eprodW : W → W := condWord (combine (· && ·) hA hB) (consT (totalOf tA tB)) (constWord [false])
/-- Registered `esum` on `pairWords (optW a) (optW b)`. -/
def esumW : W → W :=
  condWord hA (condWord hB (consT (totalOf (maxW tA tB) (cstW 1))) firstWord) secondWord

theorem eprodW_polyTime : PolyTime eprodW :=
  condWord_polyTime _ _ _ (combine_polyTime _ _ _ hA_polyTime hB_polyTime)
    (consT_polyTime (totalOf_polyTime _ _ tA_polyTime tB_polyTime)) (constWord_polyTime _)
theorem esumW_polyTime : PolyTime esumW :=
  condWord_polyTime _ _ _ hA_polyTime (condWord_polyTime _ _ _ hB_polyTime
    (consT_polyTime (totalOf_polyTime _ _ (maxW_polyTime tA_polyTime tB_polyTime) (cstW_polyTime 1)))
    firstWord_polyTime) secondWord_polyTime

theorem eprodW_spec (a b : Option Nat) : eprodW (pairWords (optW a) (optW b))=optW (eprod a b) := by
  cases a with
  | none => cases b <;> simp [eprodW,condWord_spec,combine_spec,hA,hB,optW_head,constWord] <;> rfl
  | some x =>
    cases b with
    | none => simp [eprodW,condWord_spec,combine_spec,hA,hB,optW_head,constWord]; rfl
    | some y =>
      simp only [eprodW,condWord_spec,combine_spec,hA,hB,firstWord_pair,secondWord_pair,optW_head,
        List.headD_cons,Option.isSome_some,Bool.and_self,ite_true,consT_eq,totalOf_spec,tA,tB,optW_tail]
      rw [total_eq,natBits_value,natBits_value]; rfl

theorem esumW_spec (a b : Option Nat) : esumW (pairWords (optW a) (optW b))=optW (esum a b) := by
  cases a with
  | none => cases b <;> simp [esumW,condWord_spec,hA,optW_head] <;> rfl
  | some x =>
    cases b with
    | none => simp [esumW,condWord_spec,hA,hB,optW_head]; rfl
    | some y =>
      simp only [esumW,condWord_spec,hA,hB,firstWord_pair,secondWord_pair,optW_head,List.headD_cons,
        Option.isSome_some,ite_true,consT_eq,totalOf_spec]
      rw [total_eq]
      simp only [maxW_value,cstW_value,tA,tB,firstWord_pair,secondWord_pair,optW_tail,natBits_value]; rfl

def p1 : W → W := firstWord
def p2 : W → W := fun w => firstWord (secondWord w)
def p3 : W → W := fun w => secondWord (secondWord w)
theorem p2_polyTime : PolyTime p2 := polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime
theorem p3_polyTime : PolyTime p3 := polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime

/-- Registered `esum3` on `pairWords (optW a) (pairWords (optW b) (optW c))`. -/
def esum3W : W → W :=
  condWord (fun w => headWord (p1 w))
    (condWord (fun w => headWord (p2 w))
      (condWord (fun w => headWord (p3 w))
        (consT (totalOf (maxW (fun w => tailWord (p1 w)) (maxW (fun w => tailWord (p2 w)) (fun w => tailWord (p3 w))))
          (cstW 2)))
        (fun w => esumW (pairWords (p1 w) (p2 w))))
      (fun w => esumW (pairWords (p1 w) (p3 w))))
    (fun w => esumW (pairWords (p2 w) (p3 w)))

theorem esum3W_polyTime : PolyTime esum3W := by
  have h1 : PolyTime p1 := firstWord_polyTime
  have hh : ∀p : W → W, PolyTime p → PolyTime (fun w => headWord (p w)) :=
    fun p hp => polyTime_comp (g:=headWord) headWord_polyTime hp
  have ht : ∀p : W → W, PolyTime p → PolyTime (fun w => tailWord (p w)) :=
    fun p hp => polyTime_comp (g:=tailWord) tailWord_polyTime hp
  have he : ∀p q : W → W, PolyTime p → PolyTime q → PolyTime (fun w => esumW (pairWords (p w) (q w))) :=
    fun p q hp hq => polyTime_comp (g:=esumW) esumW_polyTime (pairWith_polyTime _ _ hp hq)
  exact condWord_polyTime _ _ _ (hh _ h1) (condWord_polyTime _ _ _ (hh _ p2_polyTime)
    (condWord_polyTime _ _ _ (hh _ p3_polyTime)
      (consT_polyTime (totalOf_polyTime _ _ (maxW_polyTime (ht _ h1) (maxW_polyTime (ht _ p2_polyTime)
        (ht _ p3_polyTime))) (cstW_polyTime 2)))
      (he _ _ h1 p2_polyTime)) (he _ _ h1 p3_polyTime)) (he _ _ p2_polyTime p3_polyTime)

theorem esum3W_spec (a b c : Option Nat) :
    esum3W (pairWords (optW a) (pairWords (optW b) (optW c)))=optW (esum3 a b c) := by
  cases a with
  | none =>
    simp only [esum3W,condWord_spec,p1,p2,p3,firstWord_pair,secondWord_pair,optW_head,List.headD_cons,
      Option.isSome_none,Bool.false_eq_true,ite_false,esumW_spec]
    cases b <;> cases c <;> rfl
  | some x =>
    cases b with
    | none =>
      simp only [esum3W,condWord_spec,p1,p2,p3,firstWord_pair,secondWord_pair,optW_head,List.headD_cons,
        Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_false,ite_true,esumW_spec]
      cases c <;> rfl
    | some y =>
      cases c with
      | none =>
        simp only [esum3W,condWord_spec,p1,p2,p3,firstWord_pair,secondWord_pair,optW_head,List.headD_cons,
          Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_false,ite_true,esumW_spec]
        rfl
      | some z =>
        simp only [esum3W,condWord_spec,p1,p2,p3,firstWord_pair,secondWord_pair,optW_head,List.headD_cons,
          Option.isSome_some,ite_true,consT_eq,totalOf_spec]
        rw [total_eq]
        simp only [maxW_value,cstW_value,firstWord_pair,secondWord_pair,optW_tail,natBits_value]; rfl

/-! ## Annotation words -/

/-- Canonical word of an annotation. -/
def annW (a : Annotation) : W :=
  pairWords (ratWord a.jet.value) (pairWords (ratWord a.jet.slope) (pairWords (optW a.bounds.value)
    (pairWords (optW a.bounds.first) (pairWords (optW a.bounds.second) (natBits a.domain)))))

def pJv : W → W := firstWord
def pJs : W → W := fun w => firstWord (secondWord w)
def pOv : W → W := fun w => firstWord (secondWord (secondWord w))
def pOf : W → W := fun w => firstWord (secondWord (secondWord (secondWord w)))
def pOs : W → W := fun w => firstWord (secondWord (secondWord (secondWord (secondWord w))))
def pDm : W → W := fun w => secondWord (secondWord (secondWord (secondWord (secondWord w))))

@[simp] theorem pJv_annW (a : Annotation) : pJv (annW a)=ratWord a.jet.value := by simp [pJv,annW]
@[simp] theorem pJs_annW (a : Annotation) : pJs (annW a)=ratWord a.jet.slope := by simp [pJs,annW]
@[simp] theorem pOv_annW (a : Annotation) : pOv (annW a)=optW a.bounds.value := by simp [pOv,annW]
@[simp] theorem pOf_annW (a : Annotation) : pOf (annW a)=optW a.bounds.first := by simp [pOf,annW]
@[simp] theorem pOs_annW (a : Annotation) : pOs (annW a)=optW a.bounds.second := by simp [pOs,annW]
@[simp] theorem pDm_annW (a : Annotation) : pDm (annW a)=natBits a.domain := by simp [pDm,annW]

theorem pJv_polyTime : PolyTime pJv := firstWord_polyTime
theorem pJs_polyTime : PolyTime pJs := Reg2.p2_polyTime
theorem pOv_polyTime : PolyTime pOv := polyTime_comp (g:=firstWord) firstWord_polyTime
  (polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime)
theorem s3_polyTime' : PolyTime (fun w => secondWord (secondWord (secondWord w))) :=
  polyTime_comp (g:=secondWord) secondWord_polyTime p3_polyTime
theorem s4_polyTime' : PolyTime (fun w => secondWord (secondWord (secondWord (secondWord w)))) :=
  polyTime_comp (g:=secondWord) secondWord_polyTime s3_polyTime'
theorem pOf_polyTime : PolyTime pOf := polyTime_comp (g:=firstWord) firstWord_polyTime s3_polyTime'
theorem pOs_polyTime : PolyTime pOs := polyTime_comp (g:=firstWord) firstWord_polyTime s4_polyTime'
theorem pDm_polyTime : PolyTime pDm := polyTime_comp (g:=secondWord) secondWord_polyTime s4_polyTime'

/-- Build an annotation word from six field programs. -/
def mk6 (f1 f2 f3 f4 f5 f6 : W → W) : W → W :=
  pairWith f1 (pairWith f2 (pairWith f3 (pairWith f4 (pairWith f5 f6))))

theorem mk6_polyTime {f1 f2 f3 f4 f5 f6 : W → W} (h1 : PolyTime f1) (h2 : PolyTime f2) (h3 : PolyTime f3)
    (h4 : PolyTime f4) (h5 : PolyTime f5) (h6 : PolyTime f6) : PolyTime (mk6 f1 f2 f3 f4 f5 f6) :=
  pairWith_polyTime _ _ h1 (pairWith_polyTime _ _ h2 (pairWith_polyTime _ _ h3 (pairWith_polyTime _ _ h4
    (pairWith_polyTime _ _ h5 h6))))

theorem mk6_eq (f1 f2 f3 f4 f5 f6 : W → W) (w : W) (a : Annotation)
    (e1 : f1 w=ratWord a.jet.value) (e2 : f2 w=ratWord a.jet.slope) (e3 : f3 w=optW a.bounds.value)
    (e4 : f4 w=optW a.bounds.first) (e5 : f5 w=optW a.bounds.second) (e6 : f6 w=natBits a.domain) :
    mk6 f1 f2 f3 f4 f5 f6 w=annW a := by
  simp only [mk6,pairWith,e1,e2,e3,e4,e5,e6,annW]

/-! ## Operations -/

/-- On `pairWords x y`: apply a field projection to the left / right word. -/
def onA (p : W → W) : W → W := fun w => p (firstWord w)
def onB (p : W → W) : W → W := fun w => p (secondWord w)
theorem onA_polyTime {p : W → W} (hp : PolyTime p) : PolyTime (onA p) := polyTime_comp (g:=p) hp firstWord_polyTime
theorem onB_polyTime {p : W → W} (hp : PolyTime p) : PolyTime (onB p) := polyTime_comp (g:=p) hp secondWord_polyTime

def annNegW : W → W := mk6 (fun w => qNeg (pJv w)) (fun w => qNeg (pJs w)) pOv pOf pOs pDm

theorem annNegW_spec (a : Annotation) : annNegW (annW a)=annW a.neg :=
  mk6_eq _ _ _ _ _ _ _ _ (by simp [qNeg_spec]; rfl) (by simp [qNeg_spec]; rfl) (by simp; rfl) (by simp; rfl)
    (by simp; rfl) (by simp; rfl)

theorem annNegW_polyTime : PolyTime annNegW :=
  mk6_polyTime (polyTime_comp (g:=qNeg) qNeg_polyTime pJv_polyTime) (polyTime_comp (g:=qNeg) qNeg_polyTime pJs_polyTime)
    pOv_polyTime pOf_polyTime pOs_polyTime pDm_polyTime

def bin (op : W → W) (p : W → W) : W → W := fun w => op (pairWords (onA p w) (onB p w))
theorem bin_polyTime {op p : W → W} (ho : PolyTime op) (hp : PolyTime p) : PolyTime (bin op p) :=
  polyTime_comp (g:=op) ho (pairWith_polyTime _ _ (onA_polyTime hp) (onB_polyTime hp))

def annAddW : W → W :=
  mk6 (bin qAdd pJv) (bin qAdd pJs) (bin esumW pOv) (bin esumW pOf) (bin esumW pOs)
    (fun w => trim (maxW (onA pDm) (onB pDm) w))

theorem annAddW_spec (a b : Annotation) : annAddW (pairWords (annW a) (annW b))=annW (a.add b) :=
  mk6_eq _ _ _ _ _ _ _ _ (by simp [bin,onA,onB,qAdd_spec]; rfl) (by simp [bin,onA,onB,qAdd_spec]; rfl)
    (by simp [bin,onA,onB,esumW_spec]; rfl) (by simp [bin,onA,onB,esumW_spec]; rfl)
    (by simp [bin,onA,onB,esumW_spec]; rfl)
    (trim_natBits _ _ (by simp [onA,onB,natBits_value]; rfl))

theorem annAddW_polyTime : PolyTime annAddW :=
  mk6_polyTime (bin_polyTime qAdd_polyTime pJv_polyTime) (bin_polyTime qAdd_polyTime pJs_polyTime)
    (bin_polyTime esumW_polyTime pOv_polyTime) (bin_polyTime esumW_polyTime pOf_polyTime)
    (bin_polyTime esumW_polyTime pOs_polyTime)
    (polyTime_comp (g:=trim) trim_polyTime (maxW_polyTime (onA_polyTime pDm_polyTime) (onB_polyTime pDm_polyTime)))

/-- `eprod` of two projected option fields. -/
def ep (f g : W → W) : W → W := fun w => eprodW (pairWords (f w) (g w))
theorem ep_polyTime {f g : W → W} (hf : PolyTime f) (hg : PolyTime g) : PolyTime (ep f g) :=
  polyTime_comp (g:=eprodW) eprodW_polyTime (pairWith_polyTime _ _ hf hg)

def annMulW : W → W :=
  mk6 (bin qMul pJv)
    (fun w => qAdd (pairWords (qMul (pairWords (onA pJs w) (onB pJv w))) (qMul (pairWords (onA pJv w) (onB pJs w)))))
    (ep (onA pOv) (onB pOv))
    (fun w => esumW (pairWords (ep (onA pOf) (onB pOv) w) (ep (onA pOv) (onB pOf) w)))
    (fun w => esum3W (pairWords (ep (onA pOs) (onB pOv) w) (pairWords
      (ep (constWord (optW (some 1))) (ep (onA pOf) (onB pOf)) w) (ep (onA pOv) (onB pOs) w))))
    (fun w => trim (maxW (onA pDm) (onB pDm) w))

theorem annMulW_spec (a b : Annotation) : annMulW (pairWords (annW a) (annW b))=annW (a.mul b) :=
  mk6_eq _ _ _ _ _ _ _ _ (by simp [bin,onA,onB,qMul_spec]; rfl)
    (by simp [onA,onB,qMul_spec,qAdd_spec]; rfl) (by simp [ep,onA,onB,eprodW_spec]; rfl)
    (by simp [ep,onA,onB,eprodW_spec,esumW_spec]; rfl)
    (by simp [ep,onA,onB,constWord,eprodW_spec,esum3W_spec]; rfl)
    (trim_natBits _ _ (by simp [onA,onB,natBits_value]; rfl))

theorem annMulW_polyTime : PolyTime annMulW := by
  have hA' := fun {p : W → W} (hp : PolyTime p) => onA_polyTime hp
  have hB' := fun {p : W → W} (hp : PolyTime p) => onB_polyTime hp
  exact mk6_polyTime (bin_polyTime qMul_polyTime pJv_polyTime)
    (polyTime_comp (g:=qAdd) qAdd_polyTime (pairWith_polyTime _ _
      (polyTime_comp (g:=qMul) qMul_polyTime (pairWith_polyTime _ _ (hA' pJs_polyTime) (hB' pJv_polyTime)))
      (polyTime_comp (g:=qMul) qMul_polyTime (pairWith_polyTime _ _ (hA' pJv_polyTime) (hB' pJs_polyTime)))))
    (ep_polyTime (hA' pOv_polyTime) (hB' pOv_polyTime))
    (polyTime_comp (g:=esumW) esumW_polyTime (pairWith_polyTime _ _ (ep_polyTime (hA' pOf_polyTime) (hB' pOv_polyTime))
      (ep_polyTime (hA' pOv_polyTime) (hB' pOf_polyTime))))
    (polyTime_comp (g:=esum3W) esum3W_polyTime (pairWith_polyTime _ _ (ep_polyTime (hA' pOs_polyTime) (hB' pOv_polyTime))
      (pairWith_polyTime _ _ (ep_polyTime (constWord_polyTime _) (ep_polyTime (hA' pOf_polyTime) (hB' pOf_polyTime)))
        (ep_polyTime (hA' pOv_polyTime) (hB' pOs_polyTime)))))
    (polyTime_comp (g:=trim) trim_polyTime (maxW_polyTime (hA' pDm_polyTime) (hB' pDm_polyTime)))

/-! ### Exponents read from canonical rational words -/

theorem reciprocalExponent_eq (q : Rat) :
    reciprocalExponent q=bitLength q.den+1-bitLength q.num.natAbs := rfl
theorem magnitudeExponent_eq (q : Rat) :
    magnitudeExponent q=if q=0 then none else some (bitLength q.num.natAbs+1-bitLength q.den) := rfl

/-- `reciprocalExponent` of the rational of a canonical word. -/
def recW : W → W := fun r =>
  trim (differenceOf (fun r => succW (lenW (secondWord (secondWord r)))) (fun r => lenW (firstWord (secondWord r))) r)

theorem recW_spec (q : Rat) : recW (ratWord q)=natBits (reciprocalExponent q) := by
  apply trim_natBits
  simp [differenceOf_spec,subtract_value,Reg.succW_value,lenW_value,ratWord,encode,natBits_length,
    reciprocalExponent_eq]

theorem recW_polyTime : PolyTime recW :=
  polyTime_comp (g:=trim) trim_polyTime (differenceOf_polyTime _ _
    (polyTime_comp (g:=succW) Reg.succW_polyTime (polyTime_comp (g:=lenW) lenW_polyTime p3_polyTime))
    (polyTime_comp (g:=lenW) lenW_polyTime p2_polyTime))

/-- `magnitudeExponent` of the rational of a canonical word, as an option word. -/
def magW : W → W :=
  condWord (fun r => nonemptyWord (firstWord (secondWord r)))
    (consT (fun r => trim (differenceOf (fun r => succW (lenW (firstWord (secondWord r))))
      (fun r => lenW (secondWord (secondWord r))) r)))
    (constWord [false])

theorem num_natAbs_eq_zero (q : Rat) : q.num.natAbs=0 ↔ q=0 := by
  constructor
  · intro h; exact Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp h)
  · intro h; subst h; rfl

theorem magW_spec (q : Rat) : magW (ratWord q)=optW (magnitudeExponent q) := by
  by_cases hq : q=0
  · have h0 : natBits q.num.natAbs=[] := (natBits_eq_nil _).mpr ((num_natAbs_eq_zero q).mpr hq)
    rw [show magnitudeExponent q=none from by simp [magnitudeExponent_eq,hq]]
    simp only [magW,condWord_spec,nonemptyWord_spec,ratWord,encode,firstWord_pair,secondWord_pair,h0]
    simp [optW,constWord]
  · have hne : natBits q.num.natAbs≠[] := fun h => hq ((num_natAbs_eq_zero q).mp ((natBits_eq_nil _).mp h))
    have hd : decide (natBits q.num.natAbs≠[])=true := by simpa using hne
    simp only [magW,condWord_spec,nonemptyWord_spec,ratWord,encode,firstWord_pair,secondWord_pair,hd,
      List.headD_cons,ite_true,consT_eq,magnitudeExponent_eq,hq,ite_false,optW,differenceOf_spec]
    congr 1
    apply trim_natBits
    simp [subtract_value,Reg.succW_value,lenW_value,natBits_length]

theorem magW_polyTime : PolyTime magW :=
  condWord_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime p2_polyTime)
    (consT_polyTime (polyTime_comp (g:=trim) trim_polyTime (differenceOf_polyTime _ _
      (polyTime_comp (g:=succW) Reg.succW_polyTime (polyTime_comp (g:=lenW) lenW_polyTime p2_polyTime))
      (polyTime_comp (g:=lenW) lenW_polyTime p3_polyTime)))) (constWord_polyTime _)

/-- Registered `Annotation.constant` from any word of `q`. -/
def annConstW : W → W :=
  mk6 normW (constWord (ratWord 0)) (fun r => magW (normW r)) (constWord [false]) (constWord [false])
    (constWord [])

theorem annConstW_spec {r : W} {q : Rat} (h : Represents r q) : annConstW r=annW (Annotation.constant q) := by
  have hn := normW_ratWord h
  exact mk6_eq _ _ _ _ _ _ _ _ hn rfl (by simp only [hn,magW_spec]; rfl) rfl rfl
    (show [] = natBits 0 from Reg4.natBits_zero.symm)

theorem annConstW_polyTime : PolyTime annConstW :=
  mk6_polyTime normW_polyTime (constWord_polyTime _) (polyTime_comp (g:=magW) magW_polyTime normW_polyTime)
    (constWord_polyTime _) (constWord_polyTime _) (constWord_polyTime _)

/-- The constant word of `Annotation.parameter`. -/
def annParamW : W → W := constWord (annW Annotation.parameter)
theorem annParamW_polyTime : PolyTime annParamW := constWord_polyTime _

/-- `reciprocalExponent v + 1` from an annotation word. -/
def mInvW : W → W := fun w => trim (totalOf (fun w => recW (pJv w)) (cstW 1) w)
theorem mInvW_spec (a : Annotation) : mInvW (annW a)=natBits (reciprocalExponent a.jet.value+1) :=
  trim_natBits _ _ (by simp [totalOf_spec,total_value,recW_spec,natBits_value])
theorem mInvW_polyTime : PolyTime mInvW :=
  polyTime_comp (g:=trim) trim_polyTime (totalOf_polyTime _ _ (polyTime_comp (g:=recW) recW_polyTime pJv_polyTime)
    (cstW_polyTime 1))

/-- `optW (some (c*m))` with `m = reciprocalExponent v + 1`. -/
def someMul (c : Nat) : W → W := consT (productOf (cstW c) mInvW)
theorem someMul_spec (c : Nat) (a : Annotation) :
    someMul c (annW a)=optW (some (c*(reciprocalExponent a.jet.value+1))) := by
  simp only [someMul,consT_eq,optW,productOf_spec,product_eq,cstW_value,mInvW_spec,natBits_value]
theorem someMul_polyTime (c : Nat) : PolyTime (someMul c) :=
  consT_polyTime (productOf_polyTime _ _ (cstW_polyTime c) mInvW_polyTime)

/-- `signDomain` from an annotation word. -/
def signDomW : W → W :=
  condWord (fun w => headWord (pOf w))
    (fun w => trim (maxW pDm (totalOf (fun w => recW (pJv w)) (totalOf (fun w => tailWord (pOf w)) (cstW 2))) w))
    pDm

theorem signDomW_spec (a : Annotation) : value (signDomW (annW a))=signDomain a := by
  cases hf : a.bounds.first with
  | none =>
    have : signDomain a=a.domain := by simp [signDomain,hf]
    simp [signDomW,condWord_spec,optW_head,hf,this,natBits_value]
  | some d =>
    have : signDomain a=max a.domain (reciprocalExponent a.jet.value+d+2) := by simp [signDomain,hf]
    simp [signDomW,condWord_spec,optW_head,hf,this,natBits_value,totalOf_spec,total_value,recW_spec,optW_tail,
      trim_value]
    omega

theorem signDomW_polyTime : PolyTime signDomW :=
  condWord_polyTime _ _ _ (polyTime_comp (g:=headWord) headWord_polyTime pOf_polyTime)
    (polyTime_comp (g:=trim) trim_polyTime (maxW_polyTime pDm_polyTime (totalOf_polyTime _ _
      (polyTime_comp (g:=recW) recW_polyTime pJv_polyTime) (totalOf_polyTime _ _
        (polyTime_comp (g:=tailWord) tailWord_polyTime pOf_polyTime) (cstW_polyTime 2))))) pDm_polyTime

/-- Registered `Annotation.inv`. -/
def annInvW : W → W :=
  mk6 (fun w => qInv (pJv w))
    (fun w => qMul (pairWords (qNeg (pJs w)) (qInv (qMul (pairWords (pJv w) (pJv w))))))
    (consT mInvW)
    (fun w => eprodW (pairWords (pOf w) (someMul 2 w)))
    (fun w => esumW (pairWords (eprodW (pairWords (optW (some 1)) (eprodW (pairWords (pOf w)
      (eprodW (pairWords (pOf w) (someMul 3 w))))))) (eprodW (pairWords (pOs w) (someMul 2 w)))))
    (fun w => trim (signDomW w))

theorem jet_inv_slope (v s : Rat) : -s*(1/(v*v))=-s/(v*v) := by
  rw [Rat.div_def,Rat.div_def,Rat.one_mul]

theorem annInvW_spec (a : Annotation) : annInvW (annW a)=annW a.inv := by
  apply mk6_eq
  · simp [qInv_spec]; rfl
  · simp only [pJs_annW,pJv_annW,qNeg_spec,qMul_spec,qInv_spec,jet_inv_slope]; rfl
  · simp only [consT_eq,mInvW_spec]; rfl
  · simp only [pOf_annW,someMul_spec,eprodW_spec]; rfl
  · simp only [pOf_annW,pOs_annW,someMul_spec,eprodW_spec,esumW_spec]; rfl
  · exact trim_natBits _ _ (signDomW_spec a)

theorem annInvW_polyTime : PolyTime annInvW := by
  have e2 : ∀f g : W → W, PolyTime f → PolyTime g → PolyTime (fun w => eprodW (pairWords (f w) (g w))) :=
    fun f g hf hg => polyTime_comp (g:=eprodW) eprodW_polyTime (pairWith_polyTime _ _ hf hg)
  exact mk6_polyTime (polyTime_comp (g:=qInv) qInv_polyTime pJv_polyTime)
    (polyTime_comp (g:=qMul) qMul_polyTime (pairWith_polyTime _ _ (polyTime_comp (g:=qNeg) qNeg_polyTime pJs_polyTime)
      (polyTime_comp (g:=qInv) qInv_polyTime (polyTime_comp (g:=qMul) qMul_polyTime
        (pairWith_polyTime _ _ pJv_polyTime pJv_polyTime)))))
    (consT_polyTime mInvW_polyTime)
    (e2 _ _ pOf_polyTime (someMul_polyTime 2))
    (polyTime_comp (g:=esumW) esumW_polyTime (pairWith_polyTime _ _
      (e2 _ _ (constWord_polyTime _) (e2 _ _ pOf_polyTime (e2 _ _ pOf_polyTime (someMul_polyTime 3))))
      (e2 _ _ pOs_polyTime (someMul_polyTime 2))))
    (polyTime_comp (g:=trim) trim_polyTime signDomW_polyTime)

/-- `secondExponent` from an annotation word. -/
def secondExpW : W → W := condWord (fun w => headWord (pOs w)) (fun w => tailWord (pOs w)) (constWord [])

theorem secondExpW_spec (a : Annotation) :
    value (secondExpW (annW a))=SectionC.AnnotatedFiniteFamily.secondExponent a := by
  cases hs : a.bounds.second with
  | none => simp [secondExpW,condWord_spec,optW_head,hs,SectionC.AnnotatedFiniteFamily.secondExponent,constWord,value]
  | some k => simp [secondExpW,condWord_spec,optW_head,hs,optW_tail,natBits_value,
      SectionC.AnnotatedFiniteFamily.secondExponent]

theorem secondExpW_polyTime : PolyTime secondExpW :=
  condWord_polyTime _ _ _ (polyTime_comp (g:=headWord) headWord_polyTime pOs_polyTime)
    (polyTime_comp (g:=tailWord) tailWord_polyTime pOs_polyTime) (constWord_polyTime _)

theorem domW_spec (a : Annotation) : value (pDm (annW a))=a.domain := by simp [natBits_value]

/-! ## Size -/

theorem optW_length (o : Option Nat) : (optW o).length≤oSize o+1 := by
  cases o <;> simp [optW,oSize]

theorem annW_length (a : Annotation) : (annW a).length≤4*annSize a+27 := by
  have h1 := ratWord_length a.jet.value
  have h2 := ratWord_length a.jet.slope
  have o1 := optW_length a.bounds.value
  have o2 := optW_length a.bounds.first
  have o3 := optW_length a.bounds.second
  simp only [annW,Complexity.pairWords_length,annSize,ratSize]
  omega

end ConvexUnfolding.SectionI.Reg2
