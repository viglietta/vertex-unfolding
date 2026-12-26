module

public import ConvexUnfolding.Nets.Registered.Squeeze
public import ConvexUnfolding.Machines.Verifier.EdgeWordTools

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered `Con.sortLabel` and the stable sort of face records by `Con.recordLE`

Module `ConvexUnfolding.Nets.Registered.Sort`, namespace `ConvexUnfolding.SectionI.Reg2`.

Proved (every `PolyTime` is the unchanged `Complexity.PolyTime`, unconditional, all inputs):

* `sortLabelW`, `sortLabelW_spec : Reg.SortLabelWSpec sortLabelW`, `sortLabelW_polyTime`;
* pure list facts: `insL` (insert before the first element `b` with `le x b`), `sortL le l =
  l.foldr (insL le) []`, and `mergeSort_eq_sortL`: for a total and transitive Boolean relation
  the core `List.mergeSort` **equals** this insertion sort (from the core lemmas
  `List.mergeSort_cons` and `List.pairwise_mergeSort`; equality of lists, not of permutations);
* a generic registered insertion sort `sortGenW cmp` for any registered comparator `cmp`
  (`sortGenW_polyTime`, `sortGenW_spec : sortGenW cmp (encodeList ws) = encodeList (sortL leB ws)`
  where `leB y z = (cmp (pairWords y z)).headD false`), with the relational transport
  `sortGenW_rel`;
* `faceLEW` (registered `Con.labelLE` on the label fields of face words) and
  `sortW := sortGenW faceLEW` with `sortW_spec : Reg.SortWSpec sortW` and `sortW_polyTime`.

All loops are registered folds (`RegisteredListFold.foldWord`) whose steps are guarded with
`EdgeWordTools.guardWord` (all-input growth bound); the meaning proofs show the guard passes on
well-formed states. Nothing about distinctness of faces or geometry is claimed.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg2

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionE.RegisteredWordViews (headWord headWord_spec headWord_polyTime)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SignedRationalField (lessOf lessOf_spec lessOf_polyTime differenceOf
  differenceOf_spec differenceOf_polyTime)
open ConvexUnfolding.SectionG.EdgeWordTools (guardWord guardWord_polyTime guardWord_length guardWord_eq)
open ConvexUnfolding.SectionI.Reg (ListRel RepresentsFace revListW revListW_spec revListW_polyTime)

/-! ## `sortLabel` -/

/-- `rfl` unfoldings of CON's definitions (no equation lemma of CON is regenerated here). -/
theorem sortLabel_eq (q : SectionC.HistoryPlan.Labels) : Con.sortLabel q=
    ⟨min q.1 (min q.2.1 q.2.2),q.1+q.2.1+q.2.2-min q.1 (min q.2.1 q.2.2)-max q.1 (max q.2.1 q.2.2),
      max q.1 (max q.2.1 q.2.2)⟩ := rfl
theorem labelLE_eq (f g : BinaryTarget.FacetLabel) :
    Con.labelLE f g=decide (f.a<g.a ∨ (f.a=g.a ∧ (f.b<g.b ∨ (f.b=g.b ∧ f.c≤g.c)))) := rfl
theorem recordLE_eq (r t : BinaryTarget.FacetLabel × Rat) : Con.recordLE r t=Con.labelLE r.1 t.1 := rfl


def minW (f g : W → W) : W → W := condWord (lessOf g f) g f
def subW (f g : W → W) : W → W := differenceOf f g

@[simp] theorem minW_value (f g : W → W) (w : W) : value (minW f g w)=min (value (f w)) (value (g w)) := by
  simp only [minW,condWord_spec,lessOf_spec,List.headD_cons]
  by_cases h : value (g w)<value (f w)
  · simp [h]; omega
  · simp [h]; omega
@[simp] theorem subW_value (f g : W → W) (w : W) : value (subW f g w)=value (f w)-value (g w) := by
  simp [subW,differenceOf_spec,subtract_value]

theorem minW_polyTime {f g : W → W} (hf : PolyTime f) (hg : PolyTime g) : PolyTime (minW f g) :=
  condWord_polyTime _ _ _ (lessOf_polyTime g f hg hf) hg hf
theorem subW_polyTime {f g : W → W} (hf : PolyTime f) (hg : PolyTime g) : PolyTime (subW f g) :=
  differenceOf_polyTime f g hf hg

def la : W → W := firstWord
def lb : W → W := fun w => firstWord (secondWord w)
def lc : W → W := fun w => secondWord (secondWord w)
theorem la_polyTime : PolyTime la := firstWord_polyTime
theorem lb_polyTime : PolyTime lb := polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime
theorem lc_polyTime : PolyTime lc := polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime

def loW : W → W := minW la (minW lb lc)
def hiW : W → W := maxW la (maxW lb lc)
def midW : W → W := subW (subW (addW la (addW lb lc)) loW) hiW

/-- Registered `Con.sortLabel` on `pairWords a (pairWords b c)`. -/
def sortLabelW : W → W := pairWith loW (pairWith midW hiW)

theorem sortLabelW_polyTime : PolyTime sortLabelW := by
  have hlo : PolyTime loW := minW_polyTime la_polyTime (minW_polyTime lb_polyTime lc_polyTime)
  have hhi : PolyTime hiW := maxW_polyTime la_polyTime (maxW_polyTime lb_polyTime lc_polyTime)
  have hmid : PolyTime midW :=
    subW_polyTime (subW_polyTime (addW_polyTime la_polyTime (addW_polyTime lb_polyTime lc_polyTime)) hlo) hhi
  exact pairWith_polyTime _ _ hlo (pairWith_polyTime _ _ hmid hhi)

/-- **`SortLabelWSpec`** of the design notes §3, exactly. -/
theorem sortLabelW_spec : Reg.SortLabelWSpec sortLabelW := by
  intro aw bw cw
  refine ⟨_,_,_,rfl,?_⟩
  simp only [loW,hiW,midW,minW_value,maxW_value,addW_value,subW_value,la,lb,lc,firstWord_pair,
    secondWord_pair,sortLabel_eq,BinaryTarget.FacetLabel.mk.injEq]
  refine ⟨trivial,?_,trivial⟩
  omega

/-! ## Insertion sort equals `List.mergeSort` -/

/-- Insert `x` before the first `b` with `le x b`. -/
def insL {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | b::l => if le x b then x::b::l else b::insL le x l

/-- Insertion sort, right fold. -/
def sortL {α : Type} (le : α → α → Bool) (l : List α) : List α := l.foldr (insL le) []

theorem insL_split {α : Type} (le : α → α → Bool) (x : α) (l1 l2 : List α)
    (h1 : ∀b, b∈l1 → le x b=false) (h2 : ∀b, b∈l2 → le x b=true) : insL le x (l1++l2)=l1++x::l2 := by
  induction l1 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b l2 => simp [insL,h2 b (by simp)]
  | cons b l1 ih =>
    simp only [List.cons_append,insL,h1 b (by simp),Bool.false_eq_true,ite_false]
    rw [ih (fun c hc => h1 c (by simp [hc]))]

/-- For a total, transitive Boolean order, `List.mergeSort` is the stable insertion sort. -/
theorem mergeSort_eq_sortL {α : Type} (le : α → α → Bool)
    (trans : ∀a b c, le a b → le b c → le a c) (total : ∀a b, (le a b || le b a)=true) :
    ∀l : List α, l.mergeSort le=sortL le l := by
  intro l
  induction l with
  | nil => simp [sortL]
  | cons a l ih =>
    obtain ⟨l1,l2,h,h',hb⟩ := List.mergeSort_cons trans total a l
    have hs := List.pairwise_mergeSort trans total (a::l)
    rw [h] at hs ⊢
    have hl2 : ∀b, b∈l2 → le a b=true := by
      have := (List.pairwise_append.mp hs).2.1
      exact fun b hb => (List.pairwise_cons.mp this).1 b hb
    show l1++a::l2=insL le a (sortL le l)
    rw [← ih,h']
    exact (insL_split le a l1 l2 (fun b hm => by simpa using hb b hm) hl2).symm

theorem ListRel_insL {α β : Type} {R : α → β → Prop} (leA : α → α → Bool) (leB : β → β → Bool)
    (hle : ∀a b a' b', R a b → R a' b' → leA a a'=leB b b') {x : α} {y : β} (hxy : R x y) :
    ∀{as : List α} {bs : List β}, ListRel R as bs → ListRel R (insL leA x as) (insL leB y bs) := by
  intro as bs h
  induction h with
  | nil => exact ListRel.cons hxy ListRel.nil
  | cons hab hrest ih =>
    simp only [insL]
    rw [hle _ _ _ _ hxy hab]
    split
    · exact ListRel.cons hxy (ListRel.cons hab hrest)
    · exact ListRel.cons hab ih

theorem ListRel_sortL {α β : Type} {R : α → β → Prop} (leA : α → α → Bool) (leB : β → β → Bool)
    (hle : ∀a b a' b', R a b → R a' b' → leA a a'=leB b b') :
    ∀{as : List α} {bs : List β}, ListRel R as bs → ListRel R (sortL leA as) (sortL leB bs) := by
  intro as bs h
  induction h with
  | nil => exact ListRel.nil
  | cons hab _ ih => exact ListRel_insL leA leB hle hab ih

/-! ## Registered insertion -/

section Generic
variable (cmp : W → W)

/-- The Boolean comparison read from the comparator. -/
def leB (y z : W) : Bool := (cmp (pairWords y z)).headD false

/-- Insertion state: pending flag with the pending element, and the reversed output. -/
def stW (p : Bool) (x : W) (out : List W) : W :=
  pairWords (pairWords [p] (if p then x else [])) (encodeList out)

def pendW : W → W := fun w => headWord (firstWord (firstWord (firstWord w)))
def xOf : W → W := fun w => secondWord (firstWord (firstWord w))
def outOf : W → W := fun w => secondWord (firstWord w)
def testW : W → W := combine (· && ·) pendW (fun w => cmp (pairWords (xOf w) (secondWord w)))
def insBr : W → W := pairWith (constWord (pairWords [false] [])) (pairWith secondWord (pairWith xOf outOf))
def keepBr : W → W := pairWith (fun w => firstWord (firstWord w)) (pairWith secondWord outOf)
def insG : W → W := condWord (testW cmp) insBr keepBr
/-- Guard bound word: length `|acc| + 2|y| + 2` on `pairWords acc y`. -/
def gB : W → W := fun w => pairWords (secondWord w) (pairWords [] (firstWord w))
def insGG : W → W := guardWord (insG cmp) gB firstWord

theorem pendW_polyTime : PolyTime pendW :=
  polyTime_comp (g:=headWord) headWord_polyTime (polyTime_comp (g:=firstWord) firstWord_polyTime
    (polyTime_comp (g:=firstWord) firstWord_polyTime firstWord_polyTime))
theorem xOf_polyTime : PolyTime xOf :=
  polyTime_comp (g:=secondWord) secondWord_polyTime (polyTime_comp (g:=firstWord) firstWord_polyTime
    firstWord_polyTime)
theorem outOf_polyTime : PolyTime outOf := polyTime_comp (g:=secondWord) secondWord_polyTime firstWord_polyTime
theorem gB_polyTime : PolyTime gB :=
  pairWith_polyTime _ _ secondWord_polyTime (pair_const_polyTime [] _ firstWord_polyTime)

theorem insGG_polyTime (hc : PolyTime cmp) : PolyTime (insGG cmp) := by
  have ht : PolyTime (testW cmp) :=
    combine_polyTime _ _ _ pendW_polyTime
      (polyTime_comp (g:=cmp) hc (pairWith_polyTime _ _ xOf_polyTime secondWord_polyTime))
  have hi : PolyTime insBr :=
    pairWith_polyTime _ _ (constWord_polyTime _) (pairWith_polyTime _ _ secondWord_polyTime
      (pairWith_polyTime _ _ xOf_polyTime outOf_polyTime))
  have hk : PolyTime keepBr :=
    pairWith_polyTime _ _ (polyTime_comp (g:=firstWord) firstWord_polyTime firstWord_polyTime)
      (pairWith_polyTime _ _ secondWord_polyTime outOf_polyTime)
  exact guardWord_polyTime _ _ _ (condWord_polyTime _ _ _ ht hi hk) gB_polyTime firstWord_polyTime

theorem stW_length (p : Bool) (x : W) (out : List W) :
    (stW p x out).length=7+2*(if p then x else []).length+(encodeList out).length := by
  simp only [stW,Complexity.pairWords_length,List.length_cons,List.length_nil]
  omega

theorem insGG_step (p : Bool) (x : W) (out : List W) (y : W) :
    insGG cmp (pairWords (stW p x out) y)=
      if p && leB cmp x y then stW false x (y::x::out) else stW p x (y::out) := by
  have hG : insG cmp (pairWords (stW p x out) y)=
      if p && leB cmp x y then stW false x (y::x::out) else stW p x (y::out) := by
    cases p with
    | true =>
      simp only [insG,condWord_spec,testW,combine_spec,pendW,xOf,outOf,insBr,keepBr,pairWith,constWord,
        headWord_spec,stW,firstWord_pair,secondWord_pair,List.headD_cons,ite_true,leB]
      generalize (cmp (pairWords x y)).headD false=c
      cases c <;> simp [encodeList]
    | false =>
      simp [insG,condWord_spec,testW,combine_spec,pendW,xOf,outOf,insBr,keepBr,pairWith,
        headWord_spec,stW,firstWord_pair,secondWord_pair,encodeList]
  rw [insGG,guardWord_eq _ _ _ _ ?_,hG]
  rw [hG]
  simp only [gB,firstWord_pair,secondWord_pair]
  split
  · next h =>
    have hp : p=true := by cases p <;> simp_all
    subst hp
    simp only [stW_length,Complexity.pairWords_length,encodeList,ite_true,Bool.false_eq_true,ite_false,
      List.length_nil]
    omega
  · simp only [stW_length,Complexity.pairWords_length,encodeList,List.length_nil]
    omega

/-- Final step: emit the pending element if still pending, then reverse. -/
def finishW : W → W :=
  fun a => revListW (condWord (fun a => headWord (firstWord (firstWord a)))
    (fun a => pairWords (secondWord (firstWord a)) (secondWord a)) secondWord a)

theorem finishW_polyTime : PolyTime finishW :=
  polyTime_comp (g:=revListW) revListW_polyTime
    (condWord_polyTime _ _ _ (polyTime_comp (g:=headWord) headWord_polyTime
      (polyTime_comp (g:=firstWord) firstWord_polyTime firstWord_polyTime))
      (pairWith_polyTime _ _ outOf_polyTime secondWord_polyTime) secondWord_polyTime)

theorem finishW_stW (p : Bool) (x : W) (out : List W) :
    finishW (stW p x out)=encodeList (out.reverse++(if p then [x] else [])) := by
  cases p with
  | false => simp [finishW,condWord_spec,headWord_spec,stW,revListW_spec]
  | true =>
    simp only [finishW,condWord_spec,headWord_spec,stW,ite_true,List.headD_cons,firstWord_pair,secondWord_pair]
    rw [show pairWords x (encodeList out)=encodeList (x::out) from rfl,revListW_spec]
    simp

theorem insFold (x : W) : ∀(s out : List W) (p : Bool),
    finishW (s.foldl (fun a y => insGG cmp (pairWords a y)) (stW p x out))=
      encodeList (out.reverse++(if p then insL (leB cmp) x s else s)) := by
  intro s
  induction s with
  | nil => intro out p; cases p <;> simp [finishW_stW,insL]
  | cons y s ih =>
    intro out p
    rw [List.foldl_cons,insGG_step]
    split
    · next h =>
      have hp : p=true := by cases p <;> simp_all
      have hl : leB cmp x y=true := by subst hp; simpa using h
      subst hp
      rw [ih]
      simp [insL,hl]
    · next h =>
      rw [ih]
      cases p with
      | false => simp
      | true =>
        have hl : leB cmp x y=false := by simpa using h
        simp [insL,hl]

/-- Registered insertion: `pairWords x (encodeList s) ↦ encodeList (insL leB x s)`. -/
def insW : W → W :=
  fun w => finishW (foldWord (insGG cmp) (pairWords (pairWords (pairWords [true] (firstWord w)) []) (secondWord w)))

theorem insW_spec (x : W) (s : List W) : insW cmp (pairWords x (encodeList s))=encodeList (insL (leB cmp) x s) := by
  have e : pairWords (pairWords [true] x) []=stW true x [] := by simp [stW,encodeList]
  simp only [insW,firstWord_pair,secondWord_pair,e,foldWord_spec,insFold]
  simp

theorem insW_polyTime (hc : PolyTime cmp) : PolyTime (insW cmp) := by
  have hf := foldWord_polyTime (insGG cmp) (insGG_polyTime cmp hc) 2 2 (fun acc x => by
    show (guardWord (insG cmp) gB firstWord (pairWords acc x)).length≤_
    have := guardWord_length (insG cmp) gB firstWord (pairWords acc x)
    simp only [gB,firstWord_pair,secondWord_pair,Complexity.pairWords_length,List.length_nil] at this
    omega)
  have hinit : PolyTime (fun w => pairWords (pairWords (pairWords [true] (firstWord w)) []) (secondWord w)) :=
    pairWith_polyTime _ _ (pairWith_polyTime _ _ (pair_const_polyTime [true] _ firstWord_polyTime)
      (constWord_polyTime [])) secondWord_polyTime
  exact polyTime_comp (g:=finishW) finishW_polyTime (polyTime_comp (g:=foldWord (insGG cmp)) hf hinit)

theorem encodeList_insL_length (le : W → W → Bool) (x : W) :
    ∀s : List W, (encodeList (insL le x s)).length=(encodeList s).length+2*x.length+1 := by
  intro s
  induction s with
  | nil => simp [insL,encodeList,Complexity.pairWords_length]
  | cons b s ih =>
    simp only [insL]
    split
    · simp only [encodeList,Complexity.pairWords_length]; omega
    · simp only [encodeList,Complexity.pairWords_length,ih]; omega

/-! ## Registered insertion sort -/

def sortStep : W → W := fun w => insW cmp (pairWords (secondWord w) (firstWord w))
def sortStepG : W → W := guardWord (sortStep cmp) gB firstWord

theorem sortStepG_eq (acc : List W) (y : W) :
    sortStepG cmp (pairWords (encodeList acc) y)=encodeList (insL (leB cmp) y acc) := by
  have e : sortStep cmp (pairWords (encodeList acc) y)=encodeList (insL (leB cmp) y acc) := by
    simp [sortStep,insW_spec]
  rw [sortStepG,guardWord_eq _ _ _ _ ?_,e]
  rw [e,encodeList_insL_length]
  simp only [gB,firstWord_pair,secondWord_pair,Complexity.pairWords_length,List.length_nil]
  omega

theorem sortFold : ∀(l acc : List W),
    l.foldl (fun a y => sortStepG cmp (pairWords a y)) (encodeList acc)=
      encodeList (l.foldl (fun a y => insL (leB cmp) y a) acc) := by
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons y l ih => intro acc; rw [List.foldl_cons,sortStepG_eq,ih]; rfl

/-- **Generic registered insertion sort** with comparator `cmp`. -/
def sortGenW : W → W := fun w => foldWord (sortStepG cmp) (pairWords [] (revListW w))

theorem sortGenW_spec (ws : List W) : sortGenW cmp (encodeList ws)=encodeList (sortL (leB cmp) ws) := by
  have e0 : ([] : W)=encodeList [] := rfl
  simp only [sortGenW,revListW_spec]
  rw [e0,foldWord_spec,sortFold,List.foldl_reverse]
  rfl

theorem sortGenW_polyTime (hc : PolyTime cmp) : PolyTime (sortGenW cmp) := by
  have hstep : PolyTime (sortStepG cmp) :=
    guardWord_polyTime _ _ _ (polyTime_comp (g:=insW cmp) (insW_polyTime cmp hc)
      (pairWith_polyTime _ _ secondWord_polyTime firstWord_polyTime)) gB_polyTime firstWord_polyTime
  have hf := foldWord_polyTime (sortStepG cmp) hstep 2 2 (fun acc x => by
    show (guardWord (sortStep cmp) gB firstWord (pairWords acc x)).length≤_
    have := guardWord_length (sortStep cmp) gB firstWord (pairWords acc x)
    simp only [gB,firstWord_pair,secondWord_pair,Complexity.pairWords_length,List.length_nil] at this
    omega)
  exact polyTime_comp (g:=foldWord (sortStepG cmp)) hf (pair_const_polyTime [] _ revListW_polyTime)

/-- Relational meaning: the registered sort `List.mergeSort le` through any relation `R`
on which the comparator computes `le`. -/
theorem sortGenW_rel {α : Type} (R : W → α → Prop) (le : α → α → Bool)
    (hle : ∀y z a b, R y a → R z b → leB cmp y z=le a b)
    (trans : ∀a b c, le a b → le b c → le a c) (total : ∀a b, (le a b || le b a)=true)
    (ws : List W) (as : List α) (h : ListRel R ws as) :
    ∃ws' : List W, sortGenW cmp (encodeList ws)=encodeList ws' ∧ ListRel R ws' (as.mergeSort le) :=
  ⟨sortL (leB cmp) ws,sortGenW_spec cmp ws,by
    rw [mergeSort_eq_sortL le trans total]
    exact ListRel_sortL (leB cmp) le (fun y a z b hy hz => hle y z a b hy hz) h⟩

end Generic

/-! ## Face records -/

def fa : W → W := firstWord
def fb : W → W := fun w => firstWord (secondWord w)
def fc : W → W := fun w => firstWord (secondWord (secondWord w))

/-- The label triple carried by a face word. -/
def faceLab (w : W) : BinaryTarget.FacetLabel := ⟨value (fa w),value (fb w),value (fc w)⟩

def onL (p : W → W) : W → W := fun w => p (firstWord w)
def onR (p : W → W) : W → W := fun w => p (secondWord w)
def ltW (p : W → W) : W → W := lessOf (onL p) (onR p)
def gtW (p : W → W) : W → W := lessOf (onR p) (onL p)
def eqW (p : W → W) : W → W := combine (fun s t => !s && !t) (ltW p) (gtW p)
def leW (p : W → W) : W → W := combine (fun s _ => !s) (gtW p) (gtW p)

/-- Registered `Con.labelLE` on the label fields of two face words `pairWords y z`. -/
def faceLEW : W → W :=
  combine (· || ·) (ltW fa) (combine (· && ·) (eqW fa) (combine (· || ·) (ltW fb)
    (combine (· && ·) (eqW fb) (leW fc))))

theorem faceLEW_polyTime : PolyTime faceLEW := by
  have hfa : PolyTime fa := firstWord_polyTime
  have hfb : PolyTime fb := polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime
  have hfc : PolyTime fc := polyTime_comp (g:=firstWord) firstWord_polyTime
    (polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime)
  have hL : ∀p, PolyTime p → PolyTime (onL p) := fun p hp => polyTime_comp (g:=p) hp firstWord_polyTime
  have hR : ∀p, PolyTime p → PolyTime (onR p) := fun p hp => polyTime_comp (g:=p) hp secondWord_polyTime
  have hlt : ∀p, PolyTime p → PolyTime (ltW p) := fun p hp => lessOf_polyTime _ _ (hL p hp) (hR p hp)
  have hgt : ∀p, PolyTime p → PolyTime (gtW p) := fun p hp => lessOf_polyTime _ _ (hR p hp) (hL p hp)
  have heq : ∀p, PolyTime p → PolyTime (eqW p) := fun p hp => combine_polyTime _ _ _ (hlt p hp) (hgt p hp)
  have hle : ∀p, PolyTime p → PolyTime (leW p) := fun p hp => combine_polyTime _ _ _ (hgt p hp) (hgt p hp)
  exact combine_polyTime _ _ _ (hlt fa hfa) (combine_polyTime _ _ _ (heq fa hfa)
    (combine_polyTime _ _ _ (hlt fb hfb) (combine_polyTime _ _ _ (heq fb hfb) (hle fc hfc))))

theorem labelLE_iff (f g : BinaryTarget.FacetLabel) :
    Con.labelLE f g=true ↔ (f.a<g.a ∨ (f.a=g.a ∧ (f.b<g.b ∨ (f.b=g.b ∧ f.c≤g.c)))) := by
  simp [labelLE_eq]

theorem faceLEW_spec (y z : W) : leB faceLEW y z=Con.labelLE (faceLab y) (faceLab z) := by
  rw [Bool.eq_iff_iff,labelLE_iff]
  simp only [leB,faceLEW,combine_spec,ltW,gtW,eqW,leW,lessOf_spec,onL,onR,firstWord_pair,secondWord_pair,
    List.headD_cons,faceLab]
  simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem faceLab_of_rep {f : W} {r : BinaryTarget.FacetLabel × Rat} (h : RepresentsFace f r) : faceLab f=r.1 := by
  obtain ⟨a,b,c,ar,rfl,ha,hb,hc,_⟩ := h
  simp only [faceLab,fa,fb,fc,firstWord_pair,secondWord_pair,ha,hb,hc]

theorem recordLE_trans (a b c : BinaryTarget.FacetLabel × Rat) (h1 : Con.recordLE a b) (h2 : Con.recordLE b c) :
    Con.recordLE a c := by
  simp only [recordLE_eq,labelLE_eq,decide_eq_true_eq] at *
  omega

theorem recordLE_total (a b : BinaryTarget.FacetLabel × Rat) : (Con.recordLE a b || Con.recordLE b a)=true := by
  simp only [recordLE_eq,labelLE_eq,Bool.or_eq_true,decide_eq_true_eq]
  omega

/-- **Registered stable sort of face records by `Con.recordLE`.** -/
def sortW : W → W := sortGenW faceLEW

theorem sortW_polyTime : PolyTime sortW := sortGenW_polyTime faceLEW faceLEW_polyTime

/-- **`SortWSpec`** of the design notes §3, exactly. -/
theorem sortW_spec : Reg.SortWSpec sortW := by
  intro ws rs h
  exact sortGenW_rel faceLEW RepresentsFace Con.recordLE
    (fun y z a b hy hz => by rw [faceLEW_spec,faceLab_of_rep hy,faceLab_of_rep hz]; rfl)
    recordLE_trans recordLE_total ws rs h

end ConvexUnfolding.SectionI.Reg2
