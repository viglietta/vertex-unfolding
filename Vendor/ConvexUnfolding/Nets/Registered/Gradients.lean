module

public import ConvexUnfolding.Nets.Registered.Tools

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered reference gradients of the source fan, from registered samples

Module `ConvexUnfolding.Nets.Registered.Gradients`.

`SourceReferenceGradients.referenceGradients prev ps` (literal `reference_gradients`: one
`solve2` edge gradient per consecutive pair of samples `(Y,H)`, then the terminal gradient
`(0, -H/Y)` of the last sample) equals `firstGradient prev ps :: tailGradients prev ps`
(`referenceGradients_decomposition`, inherited). Requested by REG's `constructW` design
(the design notes §11 item 4: gradient constants as template slots).

`gradW` on `pairWords prevSample (encodeList samples)`:
* a counter loop writes the consecutive pairs (`zstep`, `iterateWord_polyTime_of_counter`);
* `Reg.mapWith` applies the registered `solve2` arithmetic (`edgeW`: registered `qmul`, `qsub`,
  `ratNeg`, total inverse `Reg.ratInvTotalW`) to every pair;
* the terminal gradient of the last sample is appended.

Proved (every `PolyTime` on all input words):
* `gradW_polyTime : PolyTime gradW`;
* **`gradW_spec`**: for sample words representing `prev` and `ps` (`SampleRep`, rationals), `gradW (pairWords prevW (encodeList sws)) = encodeList gws` with
  `ListRel GradRep gws (referenceGradients prev ps)`; in particular its head represents
  `firstGradient prev ps` and its tail `tailGradients prev ps` (`gradW_first_tail`).

Not provided: a registered `SourceConstructor.sourceHeights` (the samples themselves: backward
target pass, first-success integer-root rounding search, affine heights). See the design notes.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg3

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList encodeList_length nonemptyWord
  nonemptyWord_spec nonemptyWord_polyTime)
open ConvexUnfolding.SectionF.SignedRationalField (ratNeg ratNeg_polyTime ratNeg_encode ratNeg_value)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents qsub qmul qsub_polyTime qmul_polyTime
  qsub_represents qmul_represents)
open ConvexUnfolding.SectionI.Reg (ListRel ratWord ratWord_represents ratInvTotalW represents_invTotal
  mapWith mapWith_spec mapWith_polyTime)
open ConvexUnfolding.SectionC.SourceReferenceGradients (Sample edgeGradient terminalGradient
  referenceGradients firstGradient tailGradients referenceGradients_decomposition)

/-- A sample word `pairWords Y H`. -/
def SampleRep (w : Word) (p : Sample) : Prop :=
  ∃y h, w=pairWords y h ∧ Represents y p.1 ∧ Represents h p.2

/-- A gradient word `pairWords g1 g2`. -/
def GradRep (w : Word) (g : SectionC.SourceFanGeometry.Gradient) : Prop :=
  ∃a b, w=pairWords a b ∧ Represents a g.1 ∧ Represents b g.2

theorem represents_neg {x : Word} {q : Rat} (h : Represents x q) : Represents (ratNeg x) (-q) := by
  obtain ⟨s,n,d,rfl,hd,rfl⟩ := h
  exact ⟨!s,n,d,ratNeg_encode s n d,hd,ratNeg_value s n d⟩

theorem mul_one_div (x d : Rat) : x*(1/d)=x/d := by
  rw [Rat.div_def x d,Rat.div_def 1 d,Rat.one_mul]

/-! ## One edge gradient -/

def ngF (f : Word → Word) : Word → Word := fun w => ratNeg (f w)
def invF (f : Word → Word) : Word → Word := fun w => ratInvTotalW (f w)
def halfW : Word → Word := constWord (ratWord (1/2))

theorem ngF_polyTime (f : Word → Word) (h : PolyTime f) : PolyTime (ngF f) :=
  polyTime_comp (g:=ratNeg) ratNeg_polyTime h

theorem ratInvTotalW_polyTime' : PolyTime ratInvTotalW := Reg.ratInvTotalW_polyTime

theorem invF_polyTime (f : Word → Word) (h : PolyTime f) : PolyTime (invF f) :=
  polyTime_comp (g:=ratInvTotalW) ratInvTotalW_polyTime' h

def ea1 (w : Word) : Word := firstWord (firstWord w)
def ea2 (w : Word) : Word := secondWord (firstWord w)
def eb1 (w : Word) : Word := firstWord (secondWord w)
def eb2 (w : Word) : Word := secondWord (secondWord w)

/-- `d = (1/2)·Yb − Ya·(1/2)`. -/
def edgeD : Word → Word := qsub (qmul halfW eb1) (qmul ea1 halfW)

/-- Registered `edgeGradient a b` on `pairWords aWord bWord`. -/
def edgeW : Word → Word :=
  pairWith (qmul (qsub (qmul (ngF ea2) eb1) (qmul ea1 (ngF eb2))) (invF edgeD))
    (qmul (qsub (qmul halfW (ngF eb2)) (qmul (ngF ea2) halfW)) (invF edgeD))

/-- Registered `terminalGradient a` on a sample word. -/
def terminalW : Word → Word :=
  pairWith (constWord (ratWord 0)) (qmul (ngF secondWord) (invF firstWord))

theorem edgeW_polyTime : PolyTime edgeW := by
  have h1 : PolyTime ea1 := firstWord_polyTime.comp firstWord_polyTime
  have h2 : PolyTime ea2 := secondWord_polyTime.comp firstWord_polyTime
  have h3 : PolyTime eb1 := firstWord_polyTime.comp secondWord_polyTime
  have h4 : PolyTime eb2 := secondWord_polyTime.comp secondWord_polyTime
  have hh : PolyTime halfW := constWord_polyTime _
  have hd : PolyTime edgeD := qsub_polyTime _ _ (qmul_polyTime _ _ hh h3) (qmul_polyTime _ _ h1 hh)
  exact pairWith_polyTime _ _
    (qmul_polyTime _ _ (qsub_polyTime _ _ (qmul_polyTime _ _ (ngF_polyTime _ h2) h3)
      (qmul_polyTime _ _ h1 (ngF_polyTime _ h4))) (invF_polyTime _ hd))
    (qmul_polyTime _ _ (qsub_polyTime _ _ (qmul_polyTime _ _ hh (ngF_polyTime _ h4))
      (qmul_polyTime _ _ (ngF_polyTime _ h2) hh)) (invF_polyTime _ hd))

theorem terminalW_polyTime : PolyTime terminalW :=
  pairWith_polyTime _ _ (constWord_polyTime _)
    (qmul_polyTime _ _ (ngF_polyTime _ secondWord_polyTime) (invF_polyTime _ firstWord_polyTime))

theorem edgeW_rep {aw bw : Word} {a b : Sample} (ha : SampleRep aw a) (hb : SampleRep bw b) :
    GradRep (edgeW (pairWords aw bw)) (edgeGradient a b) := by
  obtain ⟨y1,h1,rfl,ry1,rh1⟩ := ha
  obtain ⟨y2,h2,rfl,ry2,rh2⟩ := hb
  have rH : Represents (halfW (pairWords (pairWords y1 h1) (pairWords y2 h2))) (1/2) :=
    ratWord_represents _
  have r1 : Represents (ea1 (pairWords (pairWords y1 h1) (pairWords y2 h2))) a.1 := by simpa [ea1] using ry1
  have r2 : Represents (ea2 (pairWords (pairWords y1 h1) (pairWords y2 h2))) a.2 := by simpa [ea2] using rh1
  have r3 : Represents (eb1 (pairWords (pairWords y1 h1) (pairWords y2 h2))) b.1 := by simpa [eb1] using ry2
  have r4 : Represents (eb2 (pairWords (pairWords y1 h1) (pairWords y2 h2))) b.2 := by simpa [eb2] using rh2
  have n2 := represents_neg r2
  have n4 := represents_neg r4
  have rd := qsub_represents (qmul_represents rH r3) (qmul_represents r1 rH)
  have ri := represents_invTotal rd
  refine ⟨_,_,rfl,?_,?_⟩
  · have := qmul_represents (f:=qsub (qmul (ngF ea2) eb1) (qmul ea1 (ngF eb2))) (g:=invF edgeD)
      (qsub_represents (qmul_represents n2 r3) (qmul_represents r1 n4)) ri
    rw [mul_one_div] at this
    exact this
  · have := qmul_represents (f:=qsub (qmul halfW (ngF eb2)) (qmul (ngF ea2) halfW)) (g:=invF edgeD)
      (qsub_represents (qmul_represents rH n4) (qmul_represents n2 rH)) ri
    rw [mul_one_div] at this
    exact this

theorem terminalW_rep {aw : Word} {a : Sample} (ha : SampleRep aw a) :
    GradRep (terminalW aw) (terminalGradient a) := by
  obtain ⟨y,h,rfl,ry,rh⟩ := ha
  refine ⟨_,_,rfl,ratWord_represents 0,?_⟩
  have := qmul_represents (f:=ngF secondWord) (g:=invF firstWord) (w:=pairWords y h)
    (by simpa [ngF] using represents_neg rh) (by simpa [invF] using represents_invTotal ry)
  rw [mul_one_div] at this
  exact this

/-! ## Consecutive pairs -/

def zP (a : Word) : Word := firstWord (firstWord a)
def zR (a : Word) : Word := secondWord (firstWord a)

/-- Loop state `pairWords (pairWords prev rest) acc`: emit `pairWords prev (head rest)`. -/
def zstep : Word → Word :=
  condWord (fun a => nonemptyWord (zR a))
    (pairWith (pairWith (fun a => firstWord (zR a)) (fun a => secondWord (zR a)))
      (catF secondWord (pairWith (pairWith zP (fun a => firstWord (zR a))) (constWord []))))
    (pairWith firstWord secondWord)

theorem zstep_polyTime : PolyTime zstep := by
  have hr : PolyTime zR := secondWord_polyTime.comp firstWord_polyTime
  have hp : PolyTime zP := firstWord_polyTime.comp firstWord_polyTime
  exact condWord_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime hr)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ (firstWord_polyTime.comp hr) (secondWord_polyTime.comp hr))
      (catF_polyTime _ _ secondWord_polyTime (pairWith_polyTime _ _ (pairWith_polyTime _ _ hp
        (firstWord_polyTime.comp hr)) (constWord_polyTime _))))
    (pairWith_polyTime _ _ firstWord_polyTime secondWord_polyTime)

theorem zstep_iter_polyTime : PolyTime (iterateWord zstep) := by
  apply iterateWord_polyTime_of_counter zstep zstep_polyTime 4 4
  · intro a; rw [zstep,condWord_spec]; split <;> simp [pairWith]
  · intro a
    have h := pairShape' (firstWord a)
    have h2 := pairShape' (zR a)
    rw [zstep,condWord_spec]
    split
    · simp only [pairWith,firstWord_pair,pairWords_len]; simp only [zR] at h2 ⊢; omega
    · simp [pairWith]
  · intro a
    have h := pairShape' (firstWord a)
    have h2 := pairShape' (zR a)
    rw [zstep,condWord_spec]
    split
    · simp only [pairWith,secondWord_pair,catF_spec,constWord,pairWords_len,List.length_append,
        List.length_nil]
      simp only [zR,zP] at h h2 ⊢; omega
    · simp only [pairWith,secondWord_pair]; omega

theorem zstep_cons (p s rest acc : Word) :
    zstep (pairWords (pairWords p (pairWords s rest)) acc)=
      pairWords (pairWords s rest) (acc++encodeList [pairWords p s]) := by
  have hne : pairWords s rest≠[] := by simp [pairWords]
  simp [zstep,condWord_spec,nonemptyWord_spec,zR,zP,pairWith,catF_spec,constWord,hne,encodeList]

theorem zstep_nil (p acc : Word) : zstep (pairWords (pairWords p []) acc)=pairWords (pairWords p []) acc := by
  simp [zstep,condWord_spec,nonemptyWord_spec,zR,pairWith]

theorem iter_fix2 (f : Word → Word) (a : Word) (h : f a=a) : ∀k, iter f k a=a := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ,h,ih]

theorem zip_loop : ∀(sws : List Word) (ps : List Sample), ListRel SampleRep sws ps →
    ∀(pw : Word) (p : Sample), SampleRep pw p → ∀(acc : Word) (extra : Nat),
      ∃(pws : List Word) (lw : Word),
        iter zstep (sws.length+extra) (pairWords (pairWords pw (encodeList sws)) acc)=
          pairWords (pairWords lw []) (acc++encodeList pws) ∧
        ListRel GradRep (pws.map edgeW++[terminalW lw]) (referenceGradients p ps) := by
  intro sws ps h
  induction h with
  | nil =>
    intro pw p hp acc extra
    refine ⟨[],pw,?_,ListRel.cons (terminalW_rep hp) ListRel.nil⟩
    simp only [List.length_nil,Nat.zero_add,encodeList,List.append_nil]
    exact iter_fix2 _ _ (zstep_nil pw acc) extra
  | @cons sw s sws ps hs _ ih =>
    intro pw p hp acc extra
    obtain ⟨pws,lw,e1,e2⟩ := ih sw s hs (acc++encodeList [pairWords pw sw]) extra
    refine ⟨pairWords pw sw::pws,lw,?_,?_⟩
    · rw [List.length_cons,show sws.length+1+extra=(sws.length+extra)+1 by omega,iter_succ]
      show iter zstep (sws.length+extra) (zstep (pairWords (pairWords pw (pairWords sw (encodeList sws))) acc))=_
      rw [zstep_cons,e1,List.append_assoc,← encodeList_append]
      rfl
    · exact ListRel.cons (edgeW_rep hp hs) e2

/-! ## The gradients -/

/-- Final zip state on `pairWords prevSample (encodeList samples)`. -/
def zipFin : Word → Word :=
  iterateWith zstep (pairWith (pairWith firstWord secondWord) (constWord [])) secondWord

/-- **The registered reference gradients.** -/
def gradW : Word → Word :=
  catF (fun w => mapWith (fun a => edgeW (secondWord a)) (pairWords [] (secondWord (zipFin w))))
    (pairWith (fun w => terminalW (zP (zipFin w))) (constWord []))

theorem gradW_polyTime : PolyTime gradW := by
  have hz : PolyTime zipFin :=
    iterateWith_polyTime _ _ _ zstep_iter_polyTime
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ firstWord_polyTime secondWord_polyTime)
        (constWord_polyTime _)) secondWord_polyTime
  exact catF_polyTime _ _
    (polyTime_comp (g:=mapWith (fun a => edgeW (secondWord a)))
      (mapWith_polyTime _ (polyTime_comp (g:=edgeW) edgeW_polyTime secondWord_polyTime))
      (pairWith_polyTime _ _ (constWord_polyTime []) (polyTime_comp (g:=secondWord) secondWord_polyTime hz)))
    (pairWith_polyTime _ _ (polyTime_comp (g:=fun v => terminalW (zP v))
      (polyTime_comp (g:=terminalW) terminalW_polyTime (firstWord_polyTime.comp firstWord_polyTime)) hz)
      (constWord_polyTime _))

theorem gradW_spec (pw : Word) (p : Sample) (hp : SampleRep pw p) (sws : List Word) (ps : List Sample)
    (h : ListRel SampleRep sws ps) :
    ∃gws, gradW (pairWords pw (encodeList sws))=encodeList gws ∧ ListRel GradRep gws (referenceGradients p ps) := by
  have hE := encodeList_length sws
  obtain ⟨pws,lw,e1,e2⟩ := zip_loop sws ps h pw p hp [] ((encodeList sws).length-sws.length)
  have hz : zipFin (pairWords pw (encodeList sws))=pairWords (pairWords lw []) ([]++encodeList pws) := by
    show iter zstep (secondWord (pairWords pw (encodeList sws))).length
      (pairWith (pairWith firstWord secondWord) (constWord []) (pairWords pw (encodeList sws)))=_
    simp only [secondWord_pair,pairWith,firstWord_pair,constWord]
    rw [show (encodeList sws).length=sws.length+((encodeList sws).length-sws.length) by omega]
    exact e1
  refine ⟨pws.map edgeW++[terminalW lw],?_,e2⟩
  simp only [gradW,catF_spec,hz,secondWord_pair,List.nil_append,mapWith_spec,pairWith,constWord,zP,
    firstWord_pair,encodeList_append]
  rfl

/-- Head and tail: `firstGradient` and `tailGradients`. -/
theorem gradW_first_tail (pw : Word) (p : Sample) (hp : SampleRep pw p) (sws : List Word) (ps : List Sample)
    (h : ListRel SampleRep sws ps) :
    ∃g gws, gradW (pairWords pw (encodeList sws))=pairWords g (encodeList gws) ∧
      GradRep g (firstGradient p ps) ∧ ListRel GradRep gws (tailGradients p ps) := by
  obtain ⟨gws,e,r⟩ := gradW_spec pw p hp sws ps h
  rw [referenceGradients_decomposition] at r
  cases r with
  | cons hg hr => exact ⟨_,_,e,hg,hr⟩

end ConvexUnfolding.SectionI.Reg3
