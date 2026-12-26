module

public import ConvexUnfolding.Nets.Strong.ClosedPairW
public import ConvexUnfolding.Nets.Strong.StrongTreeChecker
public import ConvexUnfolding.Machines.Verifier.TreeCheck

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered strong checker: hinge climbing, glue masks and the closed-contact scan

Module `ConvexUnfolding.Nets.Strong.StrongLayoutW`.

Proved, with every program `PolyTime` on every input word:

* `topW_spec`: on the record list `encodeList ws` (format `LayoutPlace.RepRecord`)
  of valid records, and unary `i < n`, `k < 3`, the registered hinge climb
  returns the unary pair of `StrongTreeChecker.top recs i k` (the loop runs once
  per cell of the record-list word, which is at least the record count; the
  climb is stable beyond `n` steps by `StrongTreeChecker.top_fuel`);
* `maskW_spec`: the three glue bits `[glueMask recs i j 0, … 1, … 2]`;
* `strongLayoutW_spec`: on `pairWords (encodeList ws) (encodeList ps)`, where
  `ps` represents `(List.range n).map q`, the output is
  `[StrongTreeChecker.checkStrong recs q]` (every ordered pair `i ≠ j` runs
  `ClosedPairW.strongPairW` with its glue mask);
* `checkSW_spec`: `checkSW (encodeList ws) = [StrongTreeChecker.check recs]` for
  every represented record list, where `checkSW` is the inherited registered
  `SectionG.TreeCheck.checkW` conjoined with the scan on the inherited registered
  candidate `LayoutBuild.placedW`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Strong.StrongLayoutW

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SupportingPlaneProgram
open ConvexUnfolding.SectionG.PairOverlap
open ConvexUnfolding.SectionG.LayoutTools
open ConvexUnfolding.SectionG.LayoutPlace
open ConvexUnfolding.SectionG.LayoutBuild
open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.DeterministicTreeChecker
open ConvexUnfolding.SectionI.Strong.ClosedContact
open ConvexUnfolding.SectionI.Strong.ClosedPairW
open ConvexUnfolding.SectionI.Strong.StrongTreeChecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

abbrev rep (n : Nat) : Complexity.Word := List.replicate n true

/-! ### Length facts -/

theorem iter_second_length : ∀ (k : Nat) (x : Complexity.Word), (iter secondWord k x).length≤x.length := by
  intro k
  induction k with
  | zero => intro x; exact Nat.le_refl _
  | succ k ih => intro x; rw [iter_succ]; exact Nat.le_trans (ih _) (second_length x)

theorem nthWord_length (x c : Complexity.Word) : (nthWord (pairWords x c)).length≤x.length := by
  rw [nthWord, dropWord, iterateWord_pair]
  exact Nat.le_trans (first_length _) (iter_second_length _ _)

theorem condWord_length (c f g : Prog) (w : Complexity.Word) :
    (condWord c f g w).length≤(f w).length+(g w).length := by
  rw [condWord_spec]; split <;> omega

/-! ### One hinge climb on `pairWords ctx (pairWords I K)` -/

def cI : Prog := fun a => firstWord (secondWord a)
def cK : Prog := fun a => secondWord (secondWord a)
def cRec : Prog := fun a => nthWord (pairWords (firstWord a) (cI a))
def cActive : Prog := combine (fun x y => x && !y) (isPos cI) (isTwo cK)
def cNew : Prog :=
  pairWith (fun a => recParent (cRec a))
    (condWord (isPos cK) (fun a => recRight (cRec a)) (fun a => recLeft (cRec a)))
def climbG : Prog := condWord cActive cNew secondWord
def climbStepW : Prog := ctxStep climbG

theorem cI_polyTime : PolyTime cI := firstWord_polyTime.comp secondWord_polyTime
theorem cK_polyTime : PolyTime cK := secondWord_polyTime.comp secondWord_polyTime
theorem cRec_polyTime : PolyTime cRec :=
  polyTime_comp (g:=nthWord) nthWord_polyTime (pairWith_polyTime _ _ firstWord_polyTime cI_polyTime)
theorem climbG_polyTime : PolyTime climbG :=
  condWord_polyTime _ _ _
    (combine_polyTime _ _ _ (isPos_polyTime _ cI_polyTime) (isTwo_polyTime _ cK_polyTime))
    (pairWith_polyTime _ _ (polyTime_comp (g:=recParent) recParent_polyTime cRec_polyTime)
      (condWord_polyTime _ _ _ (isPos_polyTime _ cK_polyTime)
        (polyTime_comp (g:=recRight) recRight_polyTime cRec_polyTime)
        (polyTime_comp (g:=recLeft) recLeft_polyTime cRec_polyTime)))
    secondWord_polyTime

theorem rec_field_lengths (r : Complexity.Word) :
    (recParent r).length≤r.length ∧ (recLeft r).length≤r.length ∧ (recRight r).length≤r.length := by
  have h1 := second_length r
  have h2 := second_length (secondWord r)
  have h3 := second_length (secondWord (secondWord r))
  have h4 := first_length (secondWord (secondWord r))
  have h5 := first_length (secondWord (secondWord (secondWord r)))
  have h6 := second_length (secondWord (secondWord (secondWord r)))
  simp only [recParent, recLeft, recRight]
  omega

theorem climbG_length (a : Complexity.Word) :
    (climbG a).length≤(secondWord a).length+4*(firstWord a).length+1 := by
  have hr : (cRec a).length≤(firstWord a).length := nthWord_length _ _
  have hf := rec_field_lengths (cRec a)
  have hs : (condWord (isPos cK) (fun a => recRight (cRec a)) (fun a => recLeft (cRec a)) a).length≤
      (recRight (cRec a)).length+(recLeft (cRec a)).length := condWord_length _ _ _ a
  rw [climbG, condWord_spec]
  split
  · simp only [cNew, pairWith, Complexity.pairWords_length]
    omega
  · omega

theorem climbStepW_iter_polyTime : PolyTime (iterateWord climbStepW) :=
  ctxIterate_polyTime climbG climbG_polyTime 4 1 climbG_length

/-- The hinge climb on `pairWords ctx (pairWords I K)`; it runs `|ctx|` rounds. -/
def topW : Prog := fun w => secondWord (iterateWith climbStepW (fun w => w) firstWord w)

theorem topW_polyTime : PolyTime topW :=
  polyTime_comp (g:=secondWord) secondWord_polyTime
    (iterateWith_polyTime _ _ _ climbStepW_iter_polyTime polyTime_id firstWord_polyTime)

section Represented

variable (ws : List Complexity.Word) (recs : Input) (hrec : Rel2 RepRecord ws recs)
  (hv : InputValid recs)
include hrec hv

theorem climbG_spec (i k : Nat) (hi : i<recs.length) (hk : k<3) :
    climbG (pairWords (encodeList ws) (pairWords (rep i) (rep k)))=
      pairWords (rep (climbStep recs (i, k)).1) (rep (climbStep recs (i, k)).2) := by
  have hlen : ws.length=recs.length := SectionG.LayoutTools.Rel2.length_eq hrec
  have hr : RepRecord (ws.getD i []) (recs.getD i defaultRecord) :=
    SectionG.LayoutTools.Rel2.getD hrec [] defaultRecord i (by omega)
  have hcrec : cRec (pairWords (encodeList ws) (pairWords (rep i) (rep k)))=ws.getD i [] := by
    simp [cRec, cI, nthWord_spec]
  rw [climbG, condWord_spec, cActive, combine_spec,
    isPos_spec cI _ i (by simp [cI]), isTwo_spec cK _ k (by simp [cK])]
  unfold climbStep
  by_cases hst : i=0 ∨ k=2
  · have hb : (decide (0<i) && !decide (1<k))=false := by
      rcases hst with h | h <;> subst h <;> simp
    simp only [List.headD_cons, hb, Bool.false_eq_true, ite_false, secondWord_pair, hst, ite_true]
  · have hb : (decide (0<i) && !decide (1<k))=true := by
      have h1 : 0<i := by omega
      have h2 : ¬1<k := by omega
      simp [h1, h2]
    simp only [List.headD_cons, hb, ite_true, hst, ite_false, cNew, pairWith, firstWord_pair,
      secondWord_pair]
    rw [hcrec, condWord_spec, isPos_spec cK _ k (by simp [cK])]
    simp only [hcrec, List.headD_cons]
    rw [hr.2.2.1]
    by_cases hk0 : k=0
    · subst hk0
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ite_false, ite_true]
      rw [hr.2.2.2.1]
      rfl
    · have hk0' : 0<k := by omega
      simp only [hk0', decide_true, ite_true, hk0, ite_false]
      rw [hr.2.2.2.2]
      rfl

theorem climb_iter (m : Nat) : ∀ i k, i<recs.length → k<3 →
    iter climbStepW m (pairWords (encodeList ws) (pairWords (rep i) (rep k)))=
      pairWords (encodeList ws) (pairWords (rep (climb recs m (i, k)).1) (rep (climb recs m (i, k)).2)) := by
  induction m with
  | zero => intro i k _ _; rfl
  | succ m ih =>
    intro i k hi hk
    have hstep : climbStepW (pairWords (encodeList ws) (pairWords (rep i) (rep k)))=
        pairWords (encodeList ws) (climbG (pairWords (encodeList ws) (pairWords (rep i) (rep k)))) := by
      simp only [climbStepW, ctxStep, pairWith, firstWord_pair]
    rw [iter_succ, hstep, climbG_spec ws recs hrec hv i k hi hk]
    obtain ⟨h1, h2⟩ := climbStep_range recs hv (i, k) hi hk
    rw [ih _ _ h1 h2]
    rfl

theorem topW_spec (i k : Nat) (hi : i<recs.length) (hk : k<3) :
    topW (pairWords (encodeList ws) (pairWords (rep i) (rep k)))=
      pairWords (rep (top recs i k).1) (rep (top recs i k).2) := by
  have hlen : ws.length=recs.length := SectionG.LayoutTools.Rel2.length_eq hrec
  rw [topW, iterateWith, firstWord_pair, climb_iter ws recs hrec hv _ i k hi hk, secondWord_pair,
    top_fuel recs hv i k _ hi (by have := encodeList_length ws; omega)]

end Represented

/-! ### Glue bits -/

def topAt (Rp Ip : Prog) (k : Nat) : Prog :=
  fun v => topW (pairWords (Rp v) (pairWords (Ip v) (rep k)))

theorem topAt_polyTime (Rp Ip : Prog) (k : Nat) (hR : PolyTime Rp) (hI : PolyTime Ip) :
    PolyTime (topAt Rp Ip k) :=
  polyTime_comp (g:=topW) topW_polyTime
    (pairWith_polyTime _ _ hR (pairWith_polyTime _ _ hI (constWord_polyTime _)))

def topEqW (A B : Prog) : Prog :=
  combine (· && ·) (ctrEq (fstP A) (fstP B)) (ctrEq (sndP A) (sndP B))

theorem topEqW_polyTime (A B : Prog) (hA : PolyTime A) (hB : PolyTime B) : PolyTime (topEqW A B) :=
  combine_polyTime _ _ _ (ctrEq_polyTime _ _ (fstP_polyTime A hA) (fstP_polyTime B hB))
    (ctrEq_polyTime _ _ (sndP_polyTime A hA) (sndP_polyTime B hB))

theorem topEqW_spec (A B : Prog) (v : Complexity.Word) (p q : Nat × Nat)
    (hA : A v=pairWords (rep p.1) (rep p.2)) (hB : B v=pairWords (rep q.1) (rep q.2)) :
    (topEqW A B v).headD false=decide (p=q) := by
  rw [topEqW, combine_spec, ctrEq_spec _ _ v p.1 q.1 (by simp [fstP, hA]) (by simp [fstP, hB]),
    ctrEq_spec _ _ v p.2 q.2 (by simp [sndP, hA]) (by simp [sndP, hB])]
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  by_cases h1 : p1=q1 <;> by_cases h2 : p2=q2 <;> simp [h1, h2]

def maskBitW (Rp Ip Jp : Prog) (k : Nat) : Prog :=
  combine (· || ·)
    (combine (· || ·) (topEqW (topAt Rp Ip k) (topAt Rp Jp 0)) (topEqW (topAt Rp Ip k) (topAt Rp Jp 1)))
    (topEqW (topAt Rp Ip k) (topAt Rp Jp 2))

theorem maskBitW_polyTime (Rp Ip Jp : Prog) (k : Nat) (hR : PolyTime Rp) (hI : PolyTime Ip)
    (hJ : PolyTime Jp) : PolyTime (maskBitW Rp Ip Jp k) := by
  have hi := topAt_polyTime Rp Ip k hR hI
  exact combine_polyTime _ _ _
    (combine_polyTime _ _ _ (topEqW_polyTime _ _ hi (topAt_polyTime Rp Jp 0 hR hJ))
      (topEqW_polyTime _ _ hi (topAt_polyTime Rp Jp 1 hR hJ)))
    (topEqW_polyTime _ _ hi (topAt_polyTime Rp Jp 2 hR hJ))

def maskW (Rp Ip Jp : Prog) : Prog :=
  fun v => appendWord (pairWords (maskBitW Rp Ip Jp 0 v)
    (appendWord (pairWords (maskBitW Rp Ip Jp 1 v) (maskBitW Rp Ip Jp 2 v))))

theorem maskW_polyTime (Rp Ip Jp : Prog) (hR : PolyTime Rp) (hI : PolyTime Ip) (hJ : PolyTime Jp) :
    PolyTime (maskW Rp Ip Jp) := by
  have h := polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime _ _ (maskBitW_polyTime Rp Ip Jp 0 hR hI hJ)
      (polyTime_comp (g:=appendWord) appendWord_polyTime
        (pairWith_polyTime _ _ (maskBitW_polyTime Rp Ip Jp 1 hR hI hJ)
          (maskBitW_polyTime Rp Ip Jp 2 hR hI hJ))))
  exact polyTime_congr (fun v => rfl) h

theorem maskW_spec (ws : List Complexity.Word) (recs : Input) (hrec : Rel2 RepRecord ws recs)
    (hv : InputValid recs) (Rp Ip Jp : Prog) (v : Complexity.Word) (i j : Nat)
    (hi : i<recs.length) (hj : j<recs.length)
    (hR : Rp v=encodeList ws) (hI : Ip v=rep i) (hJ : Jp v=rep j) :
    maskW Rp Ip Jp v=maskWord (glueMask recs i j) := by
  have ht : ∀ a k, a<recs.length → k<3 → ∀ Ap : Prog, Ap v=rep a →
      topAt Rp Ap k v=pairWords (rep (top recs a k).1) (rep (top recs a k).2) := by
    intro a k ha hk Ap hA
    rw [topAt, hR, hA, topW_spec ws recs hrec hv a k ha hk]
  have hb : ∀ k, k<3 → maskBitW Rp Ip Jp k v=
      [decide (top recs i k=top recs j 0) || decide (top recs i k=top recs j 1) ||
        decide (top recs i k=top recs j 2)] := by
    intro k hk
    rw [maskBitW, combine_spec, combine_spec, List.headD_cons,
      topEqW_spec _ _ v _ _ (ht i k hi hk Ip hI) (ht j 0 hj (by omega) Jp hJ),
      topEqW_spec _ _ v _ _ (ht i k hi hk Ip hI) (ht j 1 hj (by omega) Jp hJ),
      topEqW_spec _ _ v _ _ (ht i k hi hk Ip hI) (ht j 2 hj (by omega) Jp hJ)]
  rw [maskW, appendWord_pair, appendWord_pair, hb 0 (by omega), hb 1 (by omega), hb 2 (by omega)]
  rfl

/-! ### The all-pairs strong scan

The scan context is `ctx = pairWords recordsWord placedListWord`. -/

/-- On `pairWords (pairWords (pairWords (pairWords ctx ci) x) cj) y`. -/
def vCtx : Prog := fun v => firstWord (firstWord (firstWord (firstWord v)))
def vR : Prog := fun v => firstWord (vCtx v)
def vCi : Prog := fun v => secondWord (firstWord (firstWord (firstWord v)))
def vX : Prog := fun v => secondWord (firstWord (firstWord v))
def vCj : Prog := fun v => secondWord (firstWord v)
def vY : Prog := secondWord

theorem vCtx_polyTime : PolyTime vCtx :=
  firstWord_polyTime.comp (firstWord_polyTime.comp (firstWord_polyTime.comp firstWord_polyTime))
theorem vR_polyTime : PolyTime vR := polyTime_comp (g:=firstWord) firstWord_polyTime vCtx_polyTime
theorem vCi_polyTime : PolyTime vCi :=
  secondWord_polyTime.comp (firstWord_polyTime.comp (firstWord_polyTime.comp firstWord_polyTime))
theorem vX_polyTime : PolyTime vX :=
  secondWord_polyTime.comp (firstWord_polyTime.comp firstWord_polyTime)
theorem vCj_polyTime : PolyTime vCj := secondWord_polyTime.comp firstWord_polyTime

def innerS : Prog :=
  combine (· || ·) (ctrEq vCi vCj)
    (fun v => strongPairW (pairWords (vX v) (pairWords (vY v) (maskW vR vCi vCj v))))

theorem innerS_polyTime : PolyTime innerS :=
  combine_polyTime _ _ _ (ctrEq_polyTime _ _ vCi_polyTime vCj_polyTime)
    (polyTime_comp (g:=strongPairW) strongPairW_polyTime
      (pairWith_polyTime _ _ vX_polyTime
        (pairWith_polyTime _ _ secondWord_polyTime
          (maskW_polyTime _ _ _ vR_polyTime vCi_polyTime vCj_polyTime))))

/-- On `pairWords (pairWords ctx ci) x`: scan all `j` against `x`. -/
def outerS : Prog := fun u => allIdxW innerS (pairWords u (secondWord (firstWord (firstWord u))))

theorem outerS_polyTime : PolyTime outerS :=
  polyTime_comp (g:=allIdxW innerS) (allIdxW_polyTime innerS innerS_polyTime)
    (pairWith_polyTime _ _ polyTime_id
      (secondWord_polyTime.comp (firstWord_polyTime.comp firstWord_polyTime)))

/-- On `ctx = pairWords recordsWord placedListWord`. -/
def strongLayoutW : Prog := fun ctx => allIdxW outerS (pairWords ctx (secondWord ctx))

theorem strongLayoutW_polyTime : PolyTime strongLayoutW :=
  polyTime_comp (g:=allIdxW outerS) (allIdxW_polyTime outerS outerS_polyTime)
    (pairWith_polyTime _ _ polyTime_id secondWord_polyTime)

theorem strongLayoutW_spec (ws : List Complexity.Word) (recs : Input) (hrec : Rel2 RepRecord ws recs)
    (hv : InputValid recs) (ps : List Complexity.Word) (q : Nat → Triangle Rat)
    (hps : Rel2 RepTri ps ((List.range recs.length).map q)) :
    strongLayoutW (pairWords (encodeList ws) (encodeList ps))=[checkStrong recs q] := by
  have hlen : ps.length=recs.length := by simpa using SectionG.LayoutTools.Rel2.length_eq hps
  have hrep : ∀ i, i<recs.length → RepTri (ps.getD i []) (q i) := by
    intro i hi
    have := SectionG.LayoutTools.Rel2.getD hps [] (q 0) i (by omega)
    rwa [SectionG.LayoutScan.getD_range_map recs.length q _ i hi] at this
  rw [strongLayoutW, secondWord_pair, allIdxW_spec, idxAll_range, hlen, checkStrong]
  apply congrArg (fun b => [b])
  apply range_all_congr
  intro i hi
  rw [Nat.zero_add, outerS]
  simp only [firstWord_pair, secondWord_pair]
  rw [allIdxW_spec, idxAll_range, hlen, List.headD_cons]
  apply range_all_congr
  intro j hj
  rw [Nat.zero_add, innerS, combine_spec, ctrEq_spec _ _ _ i j (by simp [vCi]) (by simp [vCj])]
  have hm := maskW_spec ws recs hrec hv vR vCi vCj
    (pairWords (pairWords (pairWords (pairWords (pairWords (encodeList ws) (encodeList ps))
      (rep i)) (ps.getD i [])) (rep j)) (ps.getD j [])) i j hi hj
    (by simp [vR, vCtx]) (by simp [vCi]) (by simp [vCj])
  simp only [List.headD_cons]
  rw [hm]
  simp only [vX, vY, firstWord_pair, secondWord_pair]
  rw [strongPairW_spec _ _ (q i) (q j) _ (hrep i hi) (hrep j hj), List.headD_cons]

/-! ### The registered strong record checker -/

def checkSW : Prog :=
  combine (· && ·) SectionG.TreeCheck.checkW (fun w => strongLayoutW (pairWords w (placedW w)))

theorem checkSW_polyTime : PolyTime checkSW :=
  combine_polyTime _ _ _ SectionG.TreeCheck.checkW_polyTime
    (polyTime_comp (g:=strongLayoutW) strongLayoutW_polyTime
      (pairWith_polyTime _ _ polyTime_id placedW_polyTime))

/-- Exact agreement with `StrongTreeChecker.check` on every represented record list. -/
theorem checkSW_spec (ws : List Complexity.Word) (recs : Input) (hrec : Rel2 RepRecord ws recs) :
    checkSW (encodeList ws)=[StrongTreeChecker.check recs] := by
  rw [checkSW, combine_spec, SectionG.TreeCheck.checkW_spec ws recs hrec, List.headD_cons,
    StrongTreeChecker.check]
  by_cases hw : DeterministicTreeChecker.check recs=true
  · have hv : InputValid recs := ((check_decompose recs).mp hw).1
    obtain ⟨ps, hpw, hps⟩ := placedW_spec ws recs hrec hv
    rw [hpw, strongLayoutW_spec ws recs hrec hv ps (candidate recs) hps, List.headD_cons]
  · have hf : DeterministicTreeChecker.check recs=false := by
      cases h : DeterministicTreeChecker.check recs <;> simp_all
    simp [hf]

end ConvexUnfolding.SectionI.Strong.StrongLayoutW
