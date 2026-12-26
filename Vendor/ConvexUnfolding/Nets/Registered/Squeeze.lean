module

public import ConvexUnfolding.Nets.Registered.CoreInterface
public import ConvexUnfolding.Machines.Arithmetic.RegisteredBinaryQuotient

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered squeeze power `squeezePower ∘ withDefaults`

Module `ConvexUnfolding.Nets.Registered.Squeeze`, namespace `ConvexUnfolding.SectionI.Reg2`.

Proved (all `PolyTime` statements are the unchanged `Complexity.PolyTime`, on every input word):

* `lenBinW`: a binary word of the length of a word, `value (lenBinW w) = w.length`... applied
  to `trim`: `bitLenW`, `value (bitLenW w) = FiniteSchedule.bitLength (value w)` (`bitLenW_value`),
  via `bitLength_value : bitLength (value w) = (trim w).length`.
* linear-arithmetic combinators on binary words (`cstW`, `addW`, `mulCW`, `maxW`, `divCW`) with
  exact value lemmas and `PolyTime`;
* `squeezePowW` with `squeezePowW_spec : Reg.SqueezeWSpec squeezePowW` (the binding statement of
  the design notes §3) and `squeezePowW_polyTime` (unconditional);
* `squeeze_bound : Reg.SqueezeBound 8000 200000` (explicit numerals) and
  `schedule_k_bound`: the scheduled `k` of `Con.schedule` is at most
  `8000*(N + bitLength T + H + A + A0 + Cv + Cp) + 200000`.

Nothing geometric is claimed. The meaning is exact equality with the unchanged
`SectionB.FiniteSchedule.squeezePower (withDefaults …)` for **every** tuple of binary words
(no well-formedness hypothesis is needed: every word denotes a number).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg2

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.SectionB.FiniteSchedule
open ConvexUnfolding.SectionI.Reg (natBits natBits_value succW succW_value succW_length succW_polyTime)

/-! ## Bit length -/

theorem value_lt_pow (w : W) : value w<2^w.length := by
  induction w with
  | nil => simp [value]
  | cons b w ih =>
    show bit b+2*value w<2^(w.length+1)
    rw [Nat.pow_succ]; cases b <;> simp [bit] <;> omega

/-- `bitLength (value w)` is the length of the trimmed word. -/
theorem bitLength_value (w : W) : bitLength (value w)=(trim w).length := by
  rw [← trim_value w]
  have hc := trim_canonical w
  generalize trim w=t at *
  by_cases hz : t=[]
  · subst hz; simp [bitLength,value]
  · have hlo := canonical_lower t hc hz
    have hhi := value_lt_pow t
    have hne : value t≠0 := by
      have : 0<2^(t.length-1) := Nat.pow_pos (by decide)
      omega
    have hl : t.length≠0 := fun h => hz (List.length_eq_zero_iff.mp h)
    have h1 : t.length-1≤(value t).log2 := (Nat.le_log2 hne).mpr hlo
    have h2 : (value t).log2<t.length := (Nat.log2_lt hne).mpr hhi
    simp only [bitLength,hne,ite_false]
    omega

theorem iter_succW_value (k : Nat) (a : W) : value (iter succW k a)=value a+k := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [iter_succ,ih,succW_value]; omega

/-- Binary word of `|trim w|`. -/
def bitLenW (w : W) : W := iterateWith succW (constWord []) trim w

theorem bitLenW_value (w : W) : value (bitLenW w)=bitLength (value w) := by
  simp only [bitLenW,iterateWith,constWord,iter_succW_value,bitLength_value]
  simp [value]

theorem bitLenW_polyTime : PolyTime bitLenW :=
  iterateWith_polyTime _ _ _ (iterateWord_polyTime_of_additive succW succW_polyTime 2 succW_length)
    (constWord_polyTime []) trim_polyTime

/-! ## Linear arithmetic combinators -/

def cstW (c : Nat) : W → W := constWord (natBits c)
def addW (f g : W → W) : W → W := totalOf f g
def mulCW (c : Nat) (f : W → W) : W → W := productOf (cstW c) f
def maxW (f g : W → W) : W → W := condWord (lessOf f g) g f
def divCW (f : W → W) (c : Nat) : W → W := fun w => quotientWord (pairWith f (cstW c) w)
def bitW (f : W → W) : W → W := fun w => bitLenW (f w)

@[simp] theorem cstW_value (c : Nat) (w : W) : value (cstW c w)=c := natBits_value c
@[simp] theorem addW_value (f g : W → W) (w : W) : value (addW f g w)=value (f w)+value (g w) := by
  simp [addW,totalOf_spec,total_value]
@[simp] theorem mulCW_value (c : Nat) (f : W → W) (w : W) : value (mulCW c f w)=c*value (f w) := by
  simp [mulCW,productOf_spec,product_value]
@[simp] theorem maxW_value (f g : W → W) (w : W) : value (maxW f g w)=max (value (f w)) (value (g w)) := by
  simp only [maxW,condWord_spec,lessOf_spec,List.headD_cons]
  by_cases h : value (f w)<value (g w)
  · simp [h]; omega
  · simp [h]; omega
@[simp] theorem divCW_value (f : W → W) (c : Nat) (w : W) : value (divCW f c w)=value (f w)/c := by
  simp [divCW,pairWith,quotient_value]
@[simp] theorem bitW_value (f : W → W) (w : W) : value (bitW f w)=bitLength (value (f w)) :=
  bitLenW_value _

theorem cstW_polyTime (c : Nat) : PolyTime (cstW c) := constWord_polyTime _
theorem addW_polyTime {f g : W → W} (hf : PolyTime f) (hg : PolyTime g) : PolyTime (addW f g) :=
  totalOf_polyTime f g hf hg
theorem mulCW_polyTime (c : Nat) {f : W → W} (hf : PolyTime f) : PolyTime (mulCW c f) :=
  productOf_polyTime _ _ (cstW_polyTime c) hf
theorem maxW_polyTime {f g : W → W} (hf : PolyTime f) (hg : PolyTime g) : PolyTime (maxW f g) :=
  condWord_polyTime _ _ _ (lessOf_polyTime f g hf hg) hg hf
theorem divCW_polyTime {f : W → W} (hf : PolyTime f) (c : Nat) : PolyTime (divCW f c) :=
  polyTime_comp (g:=quotientWord) quotientWord_polyTime (pairWith_polyTime _ _ hf (cstW_polyTime c))
theorem bitW_polyTime {f : W → W} (hf : PolyTime f) : PolyTime (bitW f) :=
  polyTime_comp (g:=bitLenW) bitLenW_polyTime hf

/-! ## Input projections `(N, T, H, A, A0, Cv, Cp)` -/

def gN : W → W := firstWord
def gT : W → W := fun w => firstWord (secondWord w)
def gH : W → W := fun w => firstWord (secondWord (secondWord w))
def gA : W → W := fun w => firstWord (secondWord (secondWord (secondWord w)))
def gA0 : W → W := fun w => firstWord (secondWord (secondWord (secondWord (secondWord w))))
def gCv : W → W := fun w => firstWord (secondWord (secondWord (secondWord (secondWord (secondWord w)))))
def gCp : W → W := fun w => secondWord (secondWord (secondWord (secondWord (secondWord (secondWord w)))))

theorem s1 : PolyTime secondWord := secondWord_polyTime
theorem s2 : PolyTime (fun w => secondWord (secondWord w)) := polyTime_comp (g:=secondWord) s1 s1
theorem s3 : PolyTime (fun w => secondWord (secondWord (secondWord w))) := polyTime_comp (g:=secondWord) s1 s2
theorem s4 : PolyTime (fun w => secondWord (secondWord (secondWord (secondWord w)))) :=
  polyTime_comp (g:=secondWord) s1 s3
theorem s5 : PolyTime (fun w => secondWord (secondWord (secondWord (secondWord (secondWord w))))) :=
  polyTime_comp (g:=secondWord) s1 s4
theorem gN_polyTime : PolyTime gN := firstWord_polyTime
theorem gT_polyTime : PolyTime gT := polyTime_comp (g:=firstWord) firstWord_polyTime s1
theorem gH_polyTime : PolyTime gH := polyTime_comp (g:=firstWord) firstWord_polyTime s2
theorem gA_polyTime : PolyTime gA := polyTime_comp (g:=firstWord) firstWord_polyTime s3
theorem gA0_polyTime : PolyTime gA0 := polyTime_comp (g:=firstWord) firstWord_polyTime s4
theorem gCv_polyTime : PolyTime gCv := polyTime_comp (g:=firstWord) firstWord_polyTime s5
theorem gCp_polyTime : PolyTime gCp := polyTime_comp (g:=secondWord) s1 s5

/-! ## The eight requirements, mirrored literally -/

/-- `compressionBits H = H + 272*(2H+12) + 1 + 64`. -/
def compW : W → W := addW gH (addW (mulCW 272 (addW (mulCW 2 gH) (cstW 12))) (cstW 65))
/-- `denominatorBits` with `Cp = some Cp`. -/
def denW : W → W :=
  maxW (addW (cstW 917) (addW (bitW gN) (addW (bitW gT) compW))) (mulCW 3 gCp)
def detBitsW : W → W :=
  addW (cstW 100) (addW (mulCW 4 (bitW (addW (cstW 1799) (mulCW 2 gN)))) (mulCW 10 denW))
def refReqW : W → W :=
  addW (cstW (65550+917)) (addW (mulCW 4 (bitW gN)) (addW (mulCW 2 (bitW gT))
    (addW (mulCW 8 compW) (cstW 2))))
/-- `rowGapExponent H = H + 272*(2H+12) + 1`. -/
def rowW : W → W := addW gH (addW (mulCW 272 (addW (mulCW 2 gH) (cstW 12))) (cstW 1))
def rootReqW : W → W := divCW (addW (addW rowW (addW (cstW 91) (mulCW 4 (bitW gN)))) (cstW 1)) 2
def virtReqW : W → W :=
  divCW (addW (addW (addW rowW (addW gH (cstW (2*917+20)))) (addW (cstW 91) (mulCW 4 (bitW gN)))) (cstW 1)) 2
/-- `Bg = 16*Cv + 16`. -/
def guardReqW : W → W :=
  addW (cstW 65550) (addW (mulCW 16 (addW (mulCW 16 gCv) (cstW 16))) (addW (mulCW 40 gCv) (bitW gT)))
def domReqW : W → W := divCW (addW gA0 (cstW 1)) 2
def nbhdReqW : W → W := divCW (addW (addW gA (addW (cstW 24) (mulCW 4 denW))) (cstW 3)) 4
def gammaW : W → W := addW (cstW 2400) (addW (mulCW 4 compW) (cstW 2))
def detReqW : W → W :=
  divCW (addW (addW gA (addW detBitsW (addW gammaW (addW (cstW 1) (addW (bitW gN) (mulCW 2 (bitW gT)))))))
    (cstW 1)) 2
def suppReqW : W → W := divCW (addW (addW gA (addW (mulCW 12 gCv) (cstW 21))) (cstW 2)) 3

/-- **Registered `squeezePower ∘ withDefaults`** (Python `build_schedule`'s maximum). -/
def squeezePowW : W → W :=
  maxW refReqW (maxW rootReqW (maxW virtReqW (maxW guardReqW (maxW domReqW
    (maxW nbhdReqW (maxW detReqW suppReqW))))))

theorem compW_polyTime : PolyTime compW :=
  addW_polyTime gH_polyTime (addW_polyTime (mulCW_polyTime _ (addW_polyTime (mulCW_polyTime _ gH_polyTime)
    (cstW_polyTime _))) (cstW_polyTime _))
theorem denW_polyTime : PolyTime denW :=
  maxW_polyTime (addW_polyTime (cstW_polyTime _) (addW_polyTime (bitW_polyTime gN_polyTime)
    (addW_polyTime (bitW_polyTime gT_polyTime) compW_polyTime))) (mulCW_polyTime _ gCp_polyTime)
theorem rowW_polyTime : PolyTime rowW :=
  addW_polyTime gH_polyTime (addW_polyTime (mulCW_polyTime _ (addW_polyTime (mulCW_polyTime _ gH_polyTime)
    (cstW_polyTime _))) (cstW_polyTime _))
theorem gammaW_polyTime : PolyTime gammaW :=
  addW_polyTime (cstW_polyTime _) (addW_polyTime (mulCW_polyTime _ compW_polyTime) (cstW_polyTime _))

theorem squeezePowW_polyTime : PolyTime squeezePowW := by
  have hbN := bitW_polyTime gN_polyTime
  have hbT := bitW_polyTime gT_polyTime
  have c := cstW_polyTime
  have hdet : PolyTime detBitsW :=
    addW_polyTime (c _) (addW_polyTime (mulCW_polyTime _ (bitW_polyTime (addW_polyTime (c _)
      (mulCW_polyTime _ gN_polyTime)))) (mulCW_polyTime _ denW_polyTime))
  have href : PolyTime refReqW :=
    addW_polyTime (c _) (addW_polyTime (mulCW_polyTime _ hbN) (addW_polyTime (mulCW_polyTime _ hbT)
      (addW_polyTime (mulCW_polyTime _ compW_polyTime) (c _))))
  have hroot : PolyTime rootReqW :=
    divCW_polyTime (addW_polyTime (addW_polyTime rowW_polyTime (addW_polyTime (c _)
      (mulCW_polyTime _ hbN))) (c _)) _
  have hvirt : PolyTime virtReqW :=
    divCW_polyTime (addW_polyTime (addW_polyTime (addW_polyTime rowW_polyTime (addW_polyTime gH_polyTime (c _)))
      (addW_polyTime (c _) (mulCW_polyTime _ hbN))) (c _)) _
  have hguard : PolyTime guardReqW :=
    addW_polyTime (c _) (addW_polyTime (mulCW_polyTime _ (addW_polyTime (mulCW_polyTime _ gCv_polyTime)
      (c _))) (addW_polyTime (mulCW_polyTime _ gCv_polyTime) hbT))
  have hdom : PolyTime domReqW := divCW_polyTime (addW_polyTime gA0_polyTime (c _)) _
  have hnbhd : PolyTime nbhdReqW :=
    divCW_polyTime (addW_polyTime (addW_polyTime gA_polyTime (addW_polyTime (c _)
      (mulCW_polyTime _ denW_polyTime))) (c _)) _
  have hdreq : PolyTime detReqW :=
    divCW_polyTime (addW_polyTime (addW_polyTime gA_polyTime (addW_polyTime hdet (addW_polyTime gammaW_polyTime
      (addW_polyTime (c _) (addW_polyTime hbN (mulCW_polyTime _ hbT)))))) (c _)) _
  have hsupp : PolyTime suppReqW :=
    divCW_polyTime (addW_polyTime (addW_polyTime gA_polyTime (addW_polyTime (mulCW_polyTime _ gCv_polyTime)
      (c _))) (c _)) _
  exact maxW_polyTime href (maxW_polyTime hroot (maxW_polyTime hvirt (maxW_polyTime hguard
    (maxW_polyTime hdom (maxW_polyTime hnbhd (maxW_polyTime hdreq hsupp))))))

/-! ## Meaning -/

/-- Definitional unfolding of the inherited `ceilDiv` (an `rfl` lemma, so no equation lemma of
the inherited definition is regenerated here). -/
theorem ceilDiv_eq (a b : Nat) : ceilDiv a b=(a+b-1)/b := rfl

/-! `rfl` unfoldings of the inherited schedule definitions (no inherited equation lemma is
regenerated in this module). -/
theorem determinantBits_eq (p : Inputs) : determinantBits p=100+4*bitLength (1799+2*p.N)+10*denominatorBits p := rfl
theorem determinantRequirement_eq (p : Inputs) : determinantRequirement p=ceilDiv (p.A+determinantBits p+gammaExponent p+1+bitLength p.N+2*bitLength p.T) 2 := rfl
theorem domainRequirement_eq (p : Inputs) : domainRequirement p=ceilDiv p.A0 2 := rfl
theorem gammaExponent_eq (p : Inputs) : gammaExponent p=2400+4*compressionBits p.H+p.marginLossBits := rfl
theorem neighborhoodRequirement_eq (p : Inputs) : neighborhoodRequirement p=ceilDiv (p.A+24+4*denominatorBits p) 4 := rfl
theorem referenceRequirement_eq (p : Inputs) : referenceRequirement p=65550+917+4*bitLength p.N+2*bitLength p.T+8*compressionBits p.H+p.marginLossBits := rfl
theorem rootRequirement_eq (p : Inputs) : rootRequirement p=ceilDiv (rowGapExponent p.H+91+4*bitLength p.N) 2 := rfl
theorem squeezePower_eq (p : Inputs) : squeezePower p=max (referenceRequirement p) (max (rootRequirement p) (max (virtualRequirement p) (max (guardRequirement p) (max (domainRequirement p) (max (neighborhoodRequirement p) (max (determinantRequirement p) (supportRequirement p))))))) := rfl
theorem supportRequirement_eq (p : Inputs) : supportRequirement p=ceilDiv (p.A+12*p.Cv+21) 3 := rfl
theorem virtualRequirement_eq (p : Inputs) : virtualRequirement p=ceilDiv (virtualGapExponent p.H+91+4*bitLength p.N) 2 := rfl


/-- The schedule inputs read from an input word. -/
def inp (w : W) : Inputs :=
  withDefaults (value (gN w)) (value (gT w)) (value (gH w)) (value (gA w)) (value (gA0 w))
    (value (gCv w)) (some (value (gCp w)))

theorem compW_value (w : W) : value (compW w)=compressionBits (inp w).H := by
  simp only [compW,addW_value,mulCW_value,cstW_value,inp,withDefaults,compressionBits,rowGapExponent,
    reliefExponent]
  omega

theorem rowW_value (w : W) : value (rowW w)=rowGapExponent (inp w).H := by
  simp only [rowW,addW_value,mulCW_value,cstW_value,inp,withDefaults,rowGapExponent,reliefExponent]
  omega

theorem denW_value (w : W) : value (denW w)=denominatorBits (inp w) := by
  simp only [denW,maxW_value,addW_value,mulCW_value,cstW_value,bitW_value,compW_value]
  simp only [denominatorBits,inp,withDefaults]
  omega

theorem detBitsW_value (w : W) : value (detBitsW w)=determinantBits (inp w) := by
  simp only [detBitsW,addW_value,mulCW_value,cstW_value,bitW_value,denW_value]
  simp only [determinantBits_eq,inp,withDefaults]
  omega

theorem gammaW_value (w : W) : value (gammaW w)=gammaExponent (inp w) := by
  simp only [gammaW,addW_value,mulCW_value,cstW_value,compW_value]
  simp only [gammaExponent_eq,inp,withDefaults]
  omega

theorem refReqW_value (w : W) : value (refReqW w)=referenceRequirement (inp w) := by
  simp only [refReqW,addW_value,mulCW_value,cstW_value,bitW_value,compW_value]
  simp only [referenceRequirement_eq,inp,withDefaults]
  omega

theorem rootReqW_value (w : W) : value (rootReqW w)=rootRequirement (inp w) := by
  simp only [rootReqW,divCW_value,addW_value,mulCW_value,cstW_value,bitW_value,rowW_value]
  simp only [rootRequirement_eq,ceilDiv_eq,inp,withDefaults]
  omega

theorem virtReqW_value (w : W) : value (virtReqW w)=virtualRequirement (inp w) := by
  simp only [virtReqW,divCW_value,addW_value,mulCW_value,cstW_value,bitW_value,rowW_value]
  simp only [virtualRequirement_eq,virtualGapExponent,ceilDiv_eq,inp,withDefaults]
  omega

theorem guardReqW_value (w : W) : value (guardReqW w)=guardRequirement (inp w) := by
  simp only [guardReqW,addW_value,mulCW_value,cstW_value,bitW_value]
  simp only [guardRequirement,inp,withDefaults]
  omega

theorem domReqW_value (w : W) : value (domReqW w)=domainRequirement (inp w) := by
  simp only [domReqW,divCW_value,addW_value,cstW_value]
  simp only [domainRequirement_eq,ceilDiv_eq,inp,withDefaults]
  omega

theorem nbhdReqW_value (w : W) : value (nbhdReqW w)=neighborhoodRequirement (inp w) := by
  simp only [nbhdReqW,divCW_value,addW_value,mulCW_value,cstW_value,denW_value]
  simp only [neighborhoodRequirement_eq,ceilDiv_eq,inp,withDefaults]
  omega

theorem detReqW_value (w : W) : value (detReqW w)=determinantRequirement (inp w) := by
  simp only [detReqW,divCW_value,addW_value,mulCW_value,cstW_value,bitW_value,detBitsW_value,gammaW_value]
  simp only [determinantRequirement_eq,ceilDiv_eq,inp,withDefaults]
  omega

theorem suppReqW_value (w : W) : value (suppReqW w)=supportRequirement (inp w) := by
  simp only [suppReqW,divCW_value,addW_value,mulCW_value,cstW_value]
  simp only [supportRequirement_eq,ceilDiv_eq,inp,withDefaults]
  omega

theorem squeezePowW_value (w : W) : value (squeezePowW w)=squeezePower (inp w) := by
  simp only [squeezePowW,maxW_value,refReqW_value,rootReqW_value,virtReqW_value,guardReqW_value,
    domReqW_value,nbhdReqW_value,detReqW_value,suppReqW_value,squeezePower_eq]

/-- **`SqueezeWSpec`** of the design notes §3, exactly. -/
theorem squeezePowW_spec : Reg.SqueezeWSpec squeezePowW := by
  intro nw tw hw aw a0w cvw cpw
  rw [squeezePowW_value]
  simp only [inp,gN,gT,gH,gA,gA0,gCv,gCp,firstWord_pair,secondWord_pair]

/-! ## Linear size of the squeeze power -/

theorem bitLength_le (n : Nat) : bitLength n≤n := by
  unfold bitLength
  split
  · omega
  · have := Nat.log2_lt (n:=n) (k:=n) (by omega)
    have h2 : n<2^n := Nat.lt_two_pow_self
    have := this.mpr h2
    omega

section Bound
variable (N T H A A0 Cv Cp : Nat)

/-- The common right-hand side `8000*(N + bitLength T + H + A + A0 + Cv + Cp) + 200000`. -/
def sqB : Nat := 8000*(N+bitLength T+H+A+A0+Cv+Cp)+200000

theorem den_le : denominatorBits (withDefaults N T H A A0 Cv (some Cp))≤
    4246+N+bitLength T+545*H+3*Cp := by
  have hN := bitLength_le N
  simp only [denominatorBits,withDefaults,compressionBits,rowGapExponent,reliefExponent]
  omega

theorem req_le : ∀r, r∈requirements (withDefaults N T H A A0 Cv (some Cp)) → r≤sqB N T H A A0 Cv Cp := by
  have hN := bitLength_le N
  have hD := bitLength_le (1799+2*N)
  have hd := den_le N T H A A0 Cv Cp
  intro r hr
  simp only [requirements,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [referenceRequirement_eq,withDefaults,compressionBits,rowGapExponent,reliefExponent,sqB]
    omega
  · simp only [rootRequirement_eq,ceilDiv_eq,withDefaults,rowGapExponent,reliefExponent,sqB]
    omega
  · simp only [virtualRequirement_eq,virtualGapExponent,ceilDiv_eq,withDefaults,rowGapExponent,reliefExponent,sqB]
    omega
  · simp only [guardRequirement,withDefaults,sqB]
    omega
  · simp only [domainRequirement_eq,ceilDiv_eq,withDefaults,sqB]
    omega
  · simp only [neighborhoodRequirement_eq,ceilDiv_eq,sqB]
    simp only [withDefaults] at hd ⊢
    omega
  · simp only [determinantRequirement_eq,determinantBits_eq,gammaExponent_eq,ceilDiv_eq,sqB]
    simp only [withDefaults,compressionBits,rowGapExponent,reliefExponent] at hd ⊢
    omega
  · simp only [supportRequirement_eq,ceilDiv_eq,withDefaults,sqB]
    omega

end Bound

theorem squeezePower_le_of (p : Inputs) (B : Nat) (h : ∀r, r∈requirements p → r≤B) :
    squeezePower p≤B := by
  simp only [requirements,List.mem_cons,List.not_mem_nil,or_false] at h
  simp only [squeezePower_eq]
  have := h _ (Or.inl rfl)
  have := h _ (Or.inr (Or.inl rfl))
  have := h _ (Or.inr (Or.inr (Or.inl rfl)))
  have := h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have := h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have := h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have := h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have := h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  omega

/-- **`SqueezeBound`** with explicit numerals `c = 8000`, `d = 200000`. -/
theorem squeeze_bound : Reg.SqueezeBound 8000 200000 := fun N T H A A0 Cv Cp =>
  squeezePower_le_of _ _ (req_le N T H A A0 Cv Cp)

/-- The scheduled squeeze power of `Con.schedule` is linear in `(N, bitLength T, H, A, A0, Cv, Cp)`. -/
theorem schedule_k_bound (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) :
    (Con.schedule H x).k≤8000*(Interface.srcN x+bitLength (Interface.srcT x)+H x+o.certificate.error+
      o.certificate.domain+Con.Cv o+Con.Cp o)+200000 := by
  rw [Con.schedule_k H x o hr]
  exact squeeze_bound _ _ _ _ _ _ _

end ConvexUnfolding.SectionI.Reg2
