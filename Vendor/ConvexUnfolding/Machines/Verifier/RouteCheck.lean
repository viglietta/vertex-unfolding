module

public import ConvexUnfolding.Machines.Verifier.RouteTraversal
public import ConvexUnfolding.Input.TraversalCompleteness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `checkRoute`

Input format of `checkRouteW`:
`pairWords (ctr n) (pairWords (encodeList (es.map edgeWordOf)) (pairWords mask (encodeList (r.map visitWord))))`.
Output: one bit.

Proved here:
* generic registered scans: `allIdxW` (an indexed universal scan over an encoded list, with a
  context), `allRangeW` (a universal scan over the counters below `n`), `countTrueW`
  (`List.count true` of a word, as a counter), `findIdxW` (`sourceToOrder` as a counter);
* `checkRouteW_polyTime : PolyTime checkRouteW` on every input;
* `checkRouteW_spec`: for every mesh `m`, mask word and visit list `r`, `checkRouteW` on the
  encoded input is `[MaskAdapter.checkRoute m mask r]`;
* `routeCheckW_polyTime`, `routeCheckW_spec`: the composition with the traversal, which gives
  `[checkRoute m mask (traversal m mask)]` on
  `pairWords (ctr m.faces.length) (pairWords (encodeList (m.edges.map edgeWordOf)) mask)`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.RouteCheck

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionG.EdgeWordTools
open ConvexUnfolding.SectionG.EdgeLabelSort (p11 p12 p11_polyTime p12_polyTime tailOne_polyTime)
open ConvexUnfolding.SectionG.EdgeRecords (ctr ctr_length pairWords_nil_ctr ctr_eq_nil edgeWordOf)
open ConvexUnfolding.SectionG.RouteTraversal
open ConvexUnfolding.MaskAdapter (Mesh Edge Visit rootVisit visitAt edgeAt sourceToOrder LinkMatches
  Corresponds checkRoute traversal)
open ConvexUnfolding.MaskPermutation (Order fin3_cases)

set_option linter.unusedSimpArgs false

/-! ### Boolean word combinators -/

def andW (f g : Word → Word) : Word → Word := combine (· && ·) f g
def orW (f g : Word → Word) : Word → Word := combine (· || ·) f g
def notW (f : Word → Word) : Word → Word := combine (fun a _ => !a) f RegisteredBooleanWords.emptyWord
def eqW (f g : Word → Word) (w : Word) : Word := lenEq (pairWords (f w) (g w))

theorem andW_polyTime (f g : Word → Word) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (andW f g) :=
  combine_polyTime _ _ _ hf hg
theorem orW_polyTime (f g : Word → Word) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (orW f g) :=
  combine_polyTime _ _ _ hf hg
theorem notW_polyTime (f : Word → Word) (hf : PolyTime f) : PolyTime (notW f) :=
  combine_polyTime _ _ _ hf RegisteredBooleanWords.emptyWord_polyTime
theorem eqW_polyTime (f g : Word → Word) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (eqW f g) :=
  polyTime_comp (g:=lenEq) lenEq_polyTime (pairWith_polyTime _ _ hf hg)

theorem andW_spec (f g : Word → Word) (w : Word) : andW f g w=[(f w).headD false && (g w).headD false] :=
  combine_spec _ _ _ _
theorem orW_spec (f g : Word → Word) (w : Word) : orW f g w=[(f w).headD false || (g w).headD false] :=
  combine_spec _ _ _ _
theorem notW_spec (f : Word → Word) (w : Word) : notW f w=[!(f w).headD false] := by
  simp [notW,combine_spec]
theorem eqW_spec (f g : Word → Word) (w : Word) : eqW f g w=[decide ((f w).length=(g w).length)] := by
  simp [eqW,lenEq_pair]

theorem range_all_succ (n : Nat) (f : Nat → Bool) :
    (List.range (n+1)).all f=(f 0 && (List.range n).all (fun j => f (j+1))) := by
  rw [List.range_succ_eq_map,List.all_cons,List.all_map]; rfl

theorem range_any_succ (n : Nat) (f : Nat → Bool) :
    (List.range (n+1)).any f=(f 0 || (List.range n).any (fun j => f (j+1))) := by
  rw [List.range_succ_eq_map,List.any_cons,List.any_map]; rfl

theorem all_range_congr {n : Nat} {f g : Nat → Bool} (h : ∀i, i<n → f i=g i) :
    (List.range n).all f=(List.range n).all g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_range]
  constructor
  · intro H i hi; rw [← h i hi]; exact H i hi
  · intro H i hi; rw [h i hi]; exact H i hi

/-! ### Indexed universal scan over an encoded list -/

def aiData (test : Word → Word) (w : Word) : Word :=
  pairWords (combine (· && ·) (fun w => firstWord (p12 w))
      (fun w => test (pairWords (p11 w) (pairWords (secondWord (p12 w)) (secondWord w)))) w)
    (pairWords [] (secondWord (p12 w)))

def aiStep (test : Word → Word) : Word → Word :=
  pairWith p11 (guardWord (aiData test) (fun w => pairWords [] (p12 w)) p12)

def aiInit (w : Word) : Word := pairWords (firstWord w) (pairWords [true] [])

/-- On `pairWords ctx (encodeList xs)`: `[∀ i < |xs|, test (pairWords ctx (pairWords (ctr i) xs[i]))]`. -/
def allIdxW (test : Word → Word) (w : Word) : Word :=
  firstWord (secondWord (foldWord (aiStep test) (pairWith aiInit secondWord w)))

theorem aiStep_polyTime (test : Word → Word) (ht : PolyTime test) : PolyTime (aiStep test) :=
  pairWith_polyTime _ _ p11_polyTime (guardWord_polyTime _ _ _
    (pairWith_polyTime _ _ (combine_polyTime _ _ _
      (polyTime_comp (g:=firstWord) (f:=p12) firstWord_polyTime p12_polyTime)
      (polyTime_comp (g:=test) ht (pairWith_polyTime _ _ p11_polyTime (pairWith_polyTime _ _
        (polyTime_comp (g:=secondWord) (f:=p12) secondWord_polyTime p12_polyTime) secondWord_polyTime))))
      (pair_const_polyTime _ _ (polyTime_comp (g:=secondWord) (f:=p12) secondWord_polyTime p12_polyTime)))
    (pair_const_polyTime _ _ p12_polyTime) p12_polyTime)

theorem allIdxW_polyTime (test : Word → Word) (ht : PolyTime test) : PolyTime (allIdxW test) := by
  have hf := foldWord_polyTime (aiStep test) (aiStep_polyTime test ht) 0 2 (by
    intro acc x
    have h := guardWord_length (aiData test) (fun w => pairWords [] (p12 w)) p12 (pairWords acc x)
    have hp := pair_lengths acc
    simp only [p11,p12,firstWord_pair,Complexity.pairWords_length,List.length_nil] at h
    simp only [aiStep,pairWith,p11,p12,firstWord_pair,Complexity.pairWords_length] at h ⊢
    omega)
  exact polyTime_comp (g:=fun a => firstWord (secondWord a)) (firstWord_polyTime.comp secondWord_polyTime)
    (polyTime_comp (g:=foldWord (aiStep test)) hf (pairWith_polyTime _ _
      (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime _)) secondWord_polyTime))

theorem aiStep_spec (test : Word → Word) (ctx : Word) (ok : Bool) (k : Nat) (x : Word) :
    aiStep test (pairWords (pairWords ctx (pairWords [ok] (ctr k))) x)=
      pairWords ctx (pairWords [ok && (test (pairWords ctx (pairWords (ctr k) x))).headD false] (ctr (k+1))) := by
  have hd : aiData test (pairWords (pairWords ctx (pairWords [ok] (ctr k))) x)=
      pairWords [ok && (test (pairWords ctx (pairWords (ctr k) x))).headD false] (ctr (k+1)) := by
    simp [aiData,combine_spec,p11,p12,pairWords_nil_ctr]
  have hl : (aiData test (pairWords (pairWords ctx (pairWords [ok] (ctr k))) x)).length≤
      (pairWords [] (p12 (pairWords (pairWords ctx (pairWords [ok] (ctr k))) x))).length := by
    rw [hd]; simp [p12,Complexity.pairWords_length]; omega
  simp only [aiStep,pairWith,guardWord_eq (aiData test) (fun w => pairWords [] (p12 w)) p12 _ hl,hd]
  simp [p11]

theorem aiFold (test : Word → Word) (ctx : Word) : ∀(xs : List Word) (ok : Bool) (k : Nat),
    xs.foldl (fun a x => aiStep test (pairWords a x)) (pairWords ctx (pairWords [ok] (ctr k)))=
      pairWords ctx (pairWords [ok && (List.range xs.length).all
        (fun j => (test (pairWords ctx (pairWords (ctr (k+j)) (xs.getD j [])))).headD false)] (ctr (k+xs.length)))
  | [], ok, k => by simp
  | x::xs, ok, k => by
    rw [List.foldl_cons,aiStep_spec,aiFold test ctx xs,List.length_cons,range_all_succ]
    have hf : (fun j => (test (pairWords ctx (pairWords (ctr (k+1+j)) (xs.getD j [])))).headD false)=
        (fun j => (test (pairWords ctx (pairWords (ctr (k+(j+1))) ((x::xs).getD (j+1) [])))).headD false) := by
      funext j; rw [show k+1+j=k+(j+1) by omega]; rfl
    rw [hf,show k+1+xs.length=k+(xs.length+1) by omega]
    simp [Bool.and_assoc]

theorem allIdxW_spec (test : Word → Word) (ctx : Word) (xs : List Word) :
    allIdxW test (pairWords ctx (encodeList xs))=
      [(List.range xs.length).all (fun i => (test (pairWords ctx (pairWords (ctr i) (xs.getD i [])))).headD false)] := by
  have h := aiFold test ctx xs true 0
  simp only [Nat.zero_add,Bool.true_and] at h
  simp only [allIdxW,pairWith,aiInit,firstWord_pair,secondWord_pair,foldWord_spec]
  rw [show pairWords ctx (pairWords [true] [])=pairWords ctx (pairWords [true] (ctr 0)) from rfl,h]
  simp

/-! ### Universal scan over the counters below `n` -/

def arData (test : Word → Word) (a : Word) : Word :=
  pairWords (combine (· && ·) (fun a => firstWord (secondWord a))
      (fun a => test (pairWords (firstWord a) (secondWord (secondWord a)))) a)
    (pairWords [] (secondWord (secondWord a)))

def arStep (test : Word → Word) : Word → Word :=
  pairWith firstWord (guardWord (arData test) (fun a => pairWords [] (secondWord a)) secondWord)

/-- On `pairWords ctx (ctr n)`: `[∀ f < n, test (pairWords ctx (ctr f))]`. -/
def allRangeW (test : Word → Word) (w : Word) : Word :=
  firstWord (secondWord (iterateWord (arStep test) (pairWith aiInit secondWord w)))

theorem allRangeW_polyTime (test : Word → Word) (ht : PolyTime test) : PolyTime (allRangeW test) := by
  have s2 : PolyTime (fun a => secondWord (secondWord a)) := secondWord_polyTime.comp secondWord_polyTime
  have hs : PolyTime (arStep test) :=
    pairWith_polyTime _ _ firstWord_polyTime (guardWord_polyTime _ _ _
      (pairWith_polyTime _ _ (combine_polyTime _ _ _ (firstWord_polyTime.comp secondWord_polyTime)
        (polyTime_comp (g:=test) ht (pairWith_polyTime _ _ firstWord_polyTime s2)))
        (pair_const_polyTime _ _ s2))
      (pair_const_polyTime _ _ secondWord_polyTime) secondWord_polyTime)
  have hi := iterateWord_polyTime_ctx (arStep test) hs 0 2 (fun a => by simp [arStep,pairWith]) (by
    intro a
    have h := guardWord_length (arData test) (fun a => pairWords [] (secondWord a)) secondWord a
    have hp := pair_lengths a
    simp only [Complexity.pairWords_length,List.length_nil] at h
    simp only [arStep,pairWith,Complexity.pairWords_length]
    omega)
  exact polyTime_comp (g:=fun a => firstWord (secondWord a)) (firstWord_polyTime.comp secondWord_polyTime)
    (polyTime_comp (g:=iterateWord (arStep test)) hi (pairWith_polyTime _ _
      (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime _)) secondWord_polyTime))

theorem arStep_spec (test : Word → Word) (ctx : Word) (ok : Bool) (k : Nat) :
    arStep test (pairWords ctx (pairWords [ok] (ctr k)))=
      pairWords ctx (pairWords [ok && (test (pairWords ctx (ctr k))).headD false] (ctr (k+1))) := by
  have hd : arData test (pairWords ctx (pairWords [ok] (ctr k)))=
      pairWords [ok && (test (pairWords ctx (ctr k))).headD false] (ctr (k+1)) := by
    simp [arData,combine_spec,pairWords_nil_ctr]
  have hl : (arData test (pairWords ctx (pairWords [ok] (ctr k)))).length≤
      (pairWords [] (secondWord (pairWords ctx (pairWords [ok] (ctr k))))).length := by
    rw [hd]; simp [Complexity.pairWords_length]; omega
  simp only [arStep,pairWith,guardWord_eq (arData test) (fun a => pairWords [] (secondWord a)) secondWord _ hl,hd]
  simp

theorem arIter (test : Word → Word) (ctx : Word) : ∀(j : Nat) (ok : Bool) (k : Nat),
    iter (arStep test) j (pairWords ctx (pairWords [ok] (ctr k)))=
      pairWords ctx (pairWords [ok && (List.range j).all (fun f => (test (pairWords ctx (ctr (k+f)))).headD false)]
        (ctr (k+j)))
  | 0, ok, k => by simp
  | j+1, ok, k => by
    rw [iter_succ,arStep_spec,arIter test ctx j,range_all_succ]
    have hf : (fun f => (test (pairWords ctx (ctr (k+1+f)))).headD false)=
        (fun f => (test (pairWords ctx (ctr (k+(f+1))))).headD false) := by
      funext f; rw [show k+1+f=k+(f+1) by omega]
    rw [hf,show k+1+j=k+(j+1) by omega]
    simp [Bool.and_assoc]

theorem allRangeW_spec (test : Word → Word) (ctx : Word) (n : Nat) :
    allRangeW test (pairWords ctx (ctr n))=
      [(List.range n).all (fun f => (test (pairWords ctx (ctr f))).headD false)] := by
  have h := arIter test ctx n true 0
  simp only [Nat.zero_add,Bool.true_and] at h
  simp only [allRangeW,pairWith,aiInit,firstWord_pair,secondWord_pair,iterateWord_pair,ctr_length]
  rw [show pairWords ctx (pairWords [true] [])=pairWords ctx (pairWords [true] (ctr 0)) from rfl,h]
  simp

/-! ### Counting true cells -/

def ctStep : Word → Word :=
  pairWith (fun a => RegisteredWordViews.tailWord (firstWord a))
    (condWord (fun a => RegisteredWordViews.headWord (firstWord a)) (succWord secondWord) secondWord)

def countTrueW (w : Word) : Word := secondWord (iterateWord ctStep (pairWith (fun w => pairWords w []) (fun w => w) w))

theorem ctStep_polyTime : PolyTime ctStep :=
  pairWith_polyTime _ _ (polyTime_comp (g:=RegisteredWordViews.tailWord) RegisteredWordViews.tailWord_polyTime
    firstWord_polyTime)
    (condWord_polyTime _ _ _ (polyTime_comp (g:=RegisteredWordViews.headWord) RegisteredWordViews.headWord_polyTime
      firstWord_polyTime) (succWord_polyTime _ secondWord_polyTime) secondWord_polyTime)

theorem countTrueW_polyTime : PolyTime countTrueW := by
  have hi := iterateWord_polyTime_of_additive ctStep ctStep_polyTime 2 (by
    intro a
    have hp := pair_lengths a
    have hc := condWord_length (fun a => RegisteredWordViews.headWord (firstWord a)) (succWord secondWord) secondWord a
    have ht : (RegisteredWordViews.tailWord (firstWord a)).length≤(firstWord a).length := by
      simp [RegisteredWordViews.tailWord]
    simp only [succWord_length] at hc
    simp only [ctStep,pairWith,Complexity.pairWords_length]
    omega)
  exact polyTime_comp (g:=secondWord) secondWord_polyTime (polyTime_comp (g:=iterateWord ctStep) hi
    (pairWith_polyTime _ _ (tailOne_polyTime _ polyTime_id) polyTime_id))

theorem ctIter : ∀(ms : Word) (c : Nat),
    iter ctStep ms.length (pairWords ms (ctr c))=pairWords [] (ctr (c+ms.count true))
  | [], c => by simp
  | b::ms, c => by
    rw [List.length_cons,iter_succ]
    have hs : ctStep (pairWords (b::ms) (ctr c))=pairWords ms (ctr (c+if b then 1 else 0)) := by
      cases b <;> simp [ctStep,pairWith,condWord_spec,RegisteredWordViews.headWord_spec,
        RegisteredWordViews.tailWord,succWord,pairWords_nil_ctr]
    rw [hs,ctIter ms,List.count_cons]
    cases b <;> simp
    all_goals (rw [show c+1+List.count true ms=c+(List.count true ms+1) by omega])

theorem countTrueW_spec (ms : Word) : countTrueW ms=ctr (ms.count true) := by
  simp only [countTrueW,pairWith,iterateWord_pair]
  rw [show pairWords ms []=pairWords ms (ctr 0) from rfl,ctIter]
  simp

/-! ### `sourceToOrder` -/

def fiData : Word → Word :=
  condWord (fun w => firstWord (p12 w)) p12
    (condWord (fun w => srcEqW (pairWords (p11 w) (secondWord w)))
      (fun w => pairWords [true] (secondWord (p12 w)))
      (fun w => pairWords [false] (pairWords [] (secondWord (p12 w)))))

def fiStep : Word → Word := pairWith p11 (guardWord fiData (fun w => pairWords [] (p12 w)) p12)

def fiInit (w : Word) : Word := pairWords (firstWord w) (pairWords [false] [])

def findIdxW (w : Word) : Word :=
  secondWord (secondWord (foldWord fiStep (pairWith fiInit secondWord w)))

theorem findIdxW_polyTime : PolyTime findIdxW := by
  have hsp : PolyTime (fun w => secondWord (p12 w)) := polyTime_comp (g:=secondWord) (f:=p12) secondWord_polyTime p12_polyTime
  have hd : PolyTime fiData := condWord_polyTime _ _ _
    (polyTime_comp (g:=firstWord) (f:=p12) firstWord_polyTime p12_polyTime) p12_polyTime
    (condWord_polyTime _ _ _ (polyTime_comp (g:=srcEqW) srcEqW_polyTime
      (pairWith_polyTime _ _ p11_polyTime secondWord_polyTime))
      (pair_const_polyTime _ _ hsp) (pair_const_polyTime _ _ (pair_const_polyTime _ _ hsp)))
  have hs : PolyTime fiStep := pairWith_polyTime _ _ p11_polyTime
    (guardWord_polyTime _ _ _ hd (pair_const_polyTime _ _ p12_polyTime) p12_polyTime)
  have hf := foldWord_polyTime fiStep hs 0 2 (by
    intro acc x
    have h := guardWord_length fiData (fun w => pairWords [] (p12 w)) p12 (pairWords acc x)
    have hp := pair_lengths acc
    simp only [p11,p12,firstWord_pair,Complexity.pairWords_length,List.length_nil] at h
    simp only [fiStep,pairWith,p11,p12,firstWord_pair,Complexity.pairWords_length] at h ⊢
    omega)
  exact polyTime_comp (g:=fun a => secondWord (secondWord a)) (secondWord_polyTime.comp secondWord_polyTime)
    (polyTime_comp (g:=foldWord fiStep) hf (pairWith_polyTime _ _
      (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime _)) secondWord_polyTime))

theorem srcEqW_visit (f : Nat) (v : Visit) : srcEqW (pairWords (ctr f) (visitWord v))=[decide (f=v.source)] := by
  simp [srcEqW,lenEq_pair,visitWord]

def fiS (f : Nat) (b : Bool) (k : Nat) : Word := pairWords (ctr f) (pairWords [b] (ctr k))

theorem fiStep_true (f k : Nat) (x : Word) : fiStep (pairWords (fiS f true k) x)=fiS f true k := by
  have hd : fiData (pairWords (fiS f true k) x)=pairWords [true] (ctr k) := by
    simp [fiData,condWord_spec,fiS,p12]
  have hl : (fiData (pairWords (fiS f true k) x)).length≤(pairWords [] (p12 (pairWords (fiS f true k) x))).length := by
    rw [hd]; simp [fiS,p12,Complexity.pairWords_length]
  simp only [fiStep,pairWith,guardWord_eq fiData (fun w => pairWords [] (p12 w)) p12 _ hl,hd]
  simp [fiS,p11]

theorem fiStep_false (f k : Nat) (v : Visit) :
    fiStep (pairWords (fiS f false k) (visitWord v))=
      if (v.source==f)=true then fiS f true k else fiS f false (k+1) := by
  have hd : fiData (pairWords (fiS f false k) (visitWord v))=
      if (v.source==f)=true then pairWords [true] (ctr k) else pairWords [false] (ctr (k+1)) := by
    by_cases h : v.source=f
    · simp [fiData,condWord_spec,fiS,p11,p12,srcEqW_visit,h]
    · have h' : ¬f=v.source := fun e => h e.symm
      simp [fiData,condWord_spec,fiS,p11,p12,srcEqW_visit,h,h',pairWords_nil_ctr]
  have hl : (fiData (pairWords (fiS f false k) (visitWord v))).length≤
      (pairWords [] (p12 (pairWords (fiS f false k) (visitWord v)))).length := by
    rw [hd]; split <;> simp [fiS,p12,Complexity.pairWords_length] <;> omega
  simp only [fiStep,pairWith,guardWord_eq fiData (fun w => pairWords [] (p12 w)) p12 _ hl,hd]
  split <;> simp [fiS,p11]

theorem fiFold_true (f k : Nat) : ∀xs : List Word,
    xs.foldl (fun a x => fiStep (pairWords a x)) (fiS f true k)=fiS f true k
  | [] => rfl
  | x::xs => by rw [List.foldl_cons,fiStep_true,fiFold_true f k xs]

theorem fiFold (f : Nat) : ∀(vs : List Visit) (k : Nat),
    (vs.map visitWord).foldl (fun a x => fiStep (pairWords a x)) (fiS f false k)=
      fiS f (vs.any (fun v => v.source==f)) (k+vs.findIdx (fun v => v.source==f))
  | [], k => by simp
  | v::vs, k => by
    rw [List.map_cons,List.foldl_cons,fiStep_false,List.findIdx_cons]
    by_cases h : (v.source==f)=true
    · simp only [h,ite_true,fiFold_true,List.any_cons,Bool.true_or,Nat.add_zero]
    · simp only [h,Bool.false_eq_true,ite_false,fiFold f vs (k+1),List.any_cons,Bool.false_or]
      rw [show k+1+vs.findIdx (fun v => v.source==f)=k+(vs.findIdx (fun v => v.source==f)+1) by omega]

theorem findIdxW_spec (f : Nat) (r : List Visit) :
    findIdxW (pairWords (ctr f) (encodeList (r.map visitWord)))=ctr (sourceToOrder r f) := by
  have h := fiFold f r 0
  simp only [Nat.zero_add] at h
  simp only [findIdxW,pairWith,fiInit,firstWord_pair,secondWord_pair,foldWord_spec]
  rw [show pairWords (ctr f) (pairWords [false] [])=fiS f false 0 from rfl,h]
  simp [fiS,sourceToOrder]

/-! ### The conjunct tests -/

def tCtx (t : Word) : Word := firstWord t
def tI (t : Word) : Word := firstWord (secondWord t)
def tV (t : Word) : Word := secondWord (secondWord t)

theorem tCtx_polyTime : PolyTime tCtx := firstWord_polyTime
theorem tI_polyTime : PolyTime tI := q2_polyTime
theorem tV_polyTime : PolyTime tV := s2_polyTime

/-- Conjunct 7; context `pairWords nC R`. -/
def c7T : Word → Word :=
  andW (fun t => lenLE (pairWords (pairWords [] (q1 (tV t))) (firstWord (tCtx t))))
    (fun t => lenEq (pairWords (findIdxW (pairWords (q1 (tV t)) (secondWord (tCtx t)))) (tI t)))

theorem c7T_polyTime : PolyTime c7T := by
  have hs : PolyTime (fun t => q1 (tV t)) := qcomp q1 tV q1_polyTime tV_polyTime
  exact andW_polyTime _ _
    (polyTime_comp (g:=lenLE) lenLE_polyTime (pairWith_polyTime _ _ (pair_const_polyTime _ _ hs)
      (firstWord_polyTime.comp firstWord_polyTime)))
    (polyTime_comp (g:=lenEq) lenEq_polyTime (pairWith_polyTime _ _
      (polyTime_comp (g:=findIdxW) findIdxW_polyTime (pairWith_polyTime _ _ hs
        (secondWord_polyTime.comp firstWord_polyTime))) tI_polyTime))

theorem c7T_spec (n i : Nat) (r : List Visit) (v : Visit) :
    c7T (pairWords (pairWords (ctr n) (encodeList (r.map visitWord))) (pairWords (ctr i) (visitWord v)))=
      [decide (v.source<n ∧ sourceToOrder r v.source=i)] := by
  simp only [c7T,andW_spec,tV,tI,tCtx,firstWord_pair,secondWord_pair,q1,visitWord,findIdxW_spec,
    lenLE_pair,lenEq_pair,Complexity.pairWords_length,ctr_length,List.length_nil,List.headD_cons]
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by omega,h2⟩

/-- Conjunct 8; context `R`, element a counter. -/
def c8T (w : Word) : Word := anyWith srcEqW (pairWords (secondWord w) (firstWord w))

theorem c8T_polyTime : PolyTime c8T :=
  polyTime_comp (g:=anyWith srcEqW) (anyWith_polyTime _ srcEqW_polyTime)
    (pairWith_polyTime _ _ secondWord_polyTime firstWord_polyTime)

theorem c8_eq (r : List Visit) (f : Nat) :
    decide (sourceToOrder r f<r.length ∧ (visitAt r (sourceToOrder r f)).source=f)=r.any (fun v => v.source==f) := by
  unfold sourceToOrder
  by_cases h : r.findIdx (fun v => v.source==f)<r.length
  · have hp := List.findIdx_getElem (w:=h)
    have hv : visitAt r (r.findIdx (fun v => v.source==f))=r[r.findIdx (fun v => v.source==f)] := visitAt_eq r _ h
    have ha : r.any (fun v => v.source==f)=true := by
      rw [List.any_eq_true]; exact List.findIdx_lt_length.mp h
    rw [ha,hv]
    simp only [beq_iff_eq] at hp
    simp [h,hp]
  · have ha : r.any (fun v => v.source==f)=false := by
      apply Bool.eq_false_iff.mpr
      intro hc
      rw [List.any_eq_true] at hc
      exact h (List.findIdx_lt_length.mpr hc)
    rw [ha]
    simp [h]

/-- Order-index table: `o.index i` at index `3*ordIdx o + i`. -/
def idxTable : List Word :=
  [ctr 0,ctr 1,ctr 2, ctr 0,ctr 2,ctr 1, ctr 1,ctr 0,ctr 2, ctr 1,ctr 2,ctr 0, ctr 2,ctr 0,ctr 1,
   ctr 2,ctr 1,ctr 0]

def idxW : Word → Word := tableW idxTable

theorem idxW_spec (o : Order) (i : Fin 3) :
    idxW (pairWords (ctr (ordIdx o)) (ctr i.val))=ctr (o.index i).val := by
  cases o <;> rcases fin3_cases i with rfl | rfl | rfl <;>
    simp [idxW,tableW_pair,idxTable,ordIdx,Order.index,Order.first,Order.second,Order.third]

theorem index_zero (o : Order) : o.index 0=o.first := by simp [Order.index]
theorem index_one (o : Order) : o.index 1=o.second := by simp [Order.index]

theorem idxW_zero (o : Order) : idxW (pairWords (ctr (ordIdx o)) [])=ctr o.first.val := by
  have h := idxW_spec o 0
  rw [index_zero] at h
  exact h

theorem idxW_one (o : Order) : idxW (pairWords (ctr (ordIdx o)) [false])=ctr o.second.val := by
  have h := idxW_spec o 1
  rw [index_one] at h
  exact h

/-- Conjunct 9; context `pairWords mask (pairWords mC (pairWords E R))`. -/
def cMask (t : Word) : Word := firstWord (tCtx t)
def cM (t : Word) : Word := q2 (tCtx t)
def cE (t : Word) : Word := q3 (tCtx t)
def cR (t : Word) : Word := secondWord (secondWord (secondWord (tCtx t)))
def eW (t : Word) : Word := nthWord (pairWords (cE t) (q6 (tV t)))
def pW (t : Word) : Word := nthWord (pairWords (cR t) (q3 (tV t)))

def c9A (t : Word) : Word := lenLE (pairWords (pairWords [] (q3 (tV t))) (tI t))
def c9B (t : Word) : Word := lenLE (pairWords (pairWords [] (q6 (tV t))) (cM t))
def c9C (t : Word) : Word := RegisteredWordViews.headWord (dropCells (pairWords (cMask t) (q6 (tV t))))
def c9pl (t : Word) : Word := idxW (pairWords (q2 (pW t)) (q4 (tV t)))
def c9pr (t : Word) : Word := idxW (pairWords (q2 (pW t)) (q5 (tV t)))
def c9vf (t : Word) : Word := idxW (pairWords (q2 (tV t)) [])
def c9vs (t : Word) : Word := idxW (pairWords (q2 (tV t)) [false])

def e1 (t : Word) : Word := q1 (eW t)
def e2 (t : Word) : Word := q2 (eW t)
def e3 (t : Word) : Word := q3 (eW t)
def e4 (t : Word) : Word := q4 (eW t)
def e5 (t : Word) : Word := q5 (eW t)
def e6 (t : Word) : Word := q6 (eW t)
def psrc (t : Word) : Word := q1 (pW t)
def vsrc (t : Word) : Word := q1 (tV t)

def corr1 : Word → Word :=
  andW (eqW e1 psrc) (andW (eqW e2 vsrc) (andW (eqW c9pl e3) (andW (eqW c9pr e4)
    (andW (eqW c9vf e5) (eqW c9vs e6)))))
def corr2 : Word → Word :=
  andW (eqW e2 psrc) (andW (eqW e1 vsrc) (andW (eqW c9pl e5) (andW (eqW c9pr e6)
    (andW (eqW c9vf e3) (eqW c9vs e4)))))

def c9T : Word → Word :=
  orW (notW (fun t => nonemptyWord (tI t))) (andW c9A (andW c9B (andW c9C (orW corr1 corr2))))

theorem c9T_polyTime : PolyTime c9T := by
  have hq : ∀q : Word → Word, PolyTime q → PolyTime (fun t => q (tV t)) := fun q hq => qcomp q tV hq tV_polyTime
  have hctx : ∀q : Word → Word, PolyTime q → PolyTime (fun t => q (tCtx t)) :=
    fun q hq => qcomp q tCtx hq tCtx_polyTime
  have hE : PolyTime cE := hctx q3 q3_polyTime
  have hR : PolyTime cR := hctx _ s3_polyTime
  have heW : PolyTime eW := polyTime_comp (g:=nthWord) nthWord_polyTime (pairWith_polyTime _ _ hE (hq q6 q6_polyTime))
  have hpW : PolyTime pW := polyTime_comp (g:=nthWord) nthWord_polyTime (pairWith_polyTime _ _ hR (hq q3 q3_polyTime))
  have he : ∀q : Word → Word, PolyTime q → PolyTime (fun t => q (eW t)) := fun q hq => qcomp q eW hq heW
  have hidx : ∀f g : Word → Word, PolyTime f → PolyTime g → PolyTime (fun t => idxW (pairWords (f t) (g t))) :=
    fun f g hf hg => polyTime_comp (g:=idxW) (tableW_polyTime _) (pairWith_polyTime _ _ hf hg)
  have hpo : PolyTime (fun t => q2 (pW t)) := qcomp q2 pW q2_polyTime hpW
  have hpl : PolyTime c9pl := hidx _ _ hpo (hq q4 q4_polyTime)
  have hpr : PolyTime c9pr := hidx _ _ hpo (hq q5 q5_polyTime)
  have hvf : PolyTime c9vf := hidx _ _ (hq q2 q2_polyTime) (constWord_polyTime _)
  have hvs : PolyTime c9vs := hidx _ _ (hq q2 q2_polyTime) (constWord_polyTime _)
  have h1 : PolyTime e1 := he q1 q1_polyTime
  have h2 : PolyTime e2 := he q2 q2_polyTime
  have h3 : PolyTime e3 := he q3 q3_polyTime
  have h4 : PolyTime e4 := he q4 q4_polyTime
  have h5 : PolyTime e5 := he q5 q5_polyTime
  have h6 : PolyTime e6 := he q6 q6_polyTime
  have hps : PolyTime psrc := qcomp q1 pW q1_polyTime hpW
  have hvsr : PolyTime vsrc := hq q1 q1_polyTime
  have hc1 : PolyTime corr1 := andW_polyTime _ _ (eqW_polyTime _ _ h1 hps) (andW_polyTime _ _ (eqW_polyTime _ _ h2 hvsr)
    (andW_polyTime _ _ (eqW_polyTime _ _ hpl h3) (andW_polyTime _ _ (eqW_polyTime _ _ hpr h4)
      (andW_polyTime _ _ (eqW_polyTime _ _ hvf h5) (eqW_polyTime _ _ hvs h6)))))
  have hc2 : PolyTime corr2 := andW_polyTime _ _ (eqW_polyTime _ _ h2 hps) (andW_polyTime _ _ (eqW_polyTime _ _ h1 hvsr)
    (andW_polyTime _ _ (eqW_polyTime _ _ hpl h5) (andW_polyTime _ _ (eqW_polyTime _ _ hpr h6)
      (andW_polyTime _ _ (eqW_polyTime _ _ hvf h3) (eqW_polyTime _ _ hvs h4)))))
  have hA : PolyTime c9A := polyTime_comp (g:=lenLE) lenLE_polyTime
    (pairWith_polyTime _ _ (pair_const_polyTime _ _ (hq q3 q3_polyTime)) tI_polyTime)
  have hB : PolyTime c9B := polyTime_comp (g:=lenLE) lenLE_polyTime
    (pairWith_polyTime _ _ (pair_const_polyTime _ _ (hq q6 q6_polyTime)) (hctx q2 q2_polyTime))
  have hC : PolyTime c9C := polyTime_comp (g:=RegisteredWordViews.headWord) RegisteredWordViews.headWord_polyTime
    (polyTime_comp (g:=dropCells) dropCells_polyTime (pairWith_polyTime _ _ (hctx firstWord firstWord_polyTime)
      (hq q6 q6_polyTime)))
  exact orW_polyTime _ _ (notW_polyTime _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime tI_polyTime))
    (andW_polyTime _ _ hA (andW_polyTime _ _ hB (andW_polyTime _ _ hC (orW_polyTime _ _ hc1 hc2))))

theorem fin_val_eq (a b : Fin 3) : decide (a.val=b.val)=decide (a=b) := by
  apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]

def ctx9 (m : Mesh) (mask : Word) (r : List Visit) : Word :=
  pairWords mask (pairWords (ctr m.edges.length) (pairWords (encodeList (m.edges.map edgeWordOf))
    (encodeList (r.map visitWord))))

theorem c9T_spec (m : Mesh) (mask : Word) (r : List Visit) (i : Nat) (hi : i<r.length) :
    c9T (pairWords (ctx9 m mask r) (pairWords (ctr i) (visitWord r[i])))=
      [decide (i=0) || decide (LinkMatches m mask r i)] := by
  have hvi : visitAt r i=r[i] := visitAt_eq r i hi
  generalize hv : r[i]=v at hvi
  have hZ : notW (fun t => nonemptyWord (tI t)) (pairWords (ctx9 m mask r) (pairWords (ctr i) (visitWord v)))=
      [decide (i=0)] := by
    simp [notW_spec,tI,nonemptyWord_spec,ctr_eq_nil]
  have hA : c9A (pairWords (ctx9 m mask r) (pairWords (ctr i) (visitWord v)))=[decide (v.parent<i)] := by
    simp only [c9A,tV,tI,firstWord_pair,secondWord_pair,q3,visitWord,lenLE_pair,Complexity.pairWords_length,
      ctr_length,List.length_nil]
    apply congrArg (fun b => [b]); apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]; constructor <;> intro h <;> omega
  have hB : c9B (pairWords (ctx9 m mask r) (pairWords (ctr i) (visitWord v)))=[decide (v.edge<m.edges.length)] := by
    simp only [c9B,tV,cM,tCtx,ctx9,firstWord_pair,secondWord_pair,q2,q6,visitWord,lenLE_pair,
      Complexity.pairWords_length,ctr_length,List.length_nil]
    apply congrArg (fun b => [b]); apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]; constructor <;> intro h <;> omega
  have hC : c9C (pairWords (ctx9 m mask r) (pairWords (ctr i) (visitWord v)))=[mask.getD v.edge false] := by
    simp only [c9C,tV,cMask,tCtx,ctx9,firstWord_pair,secondWord_pair,q6,visitWord,dropCells_head]
  simp only [c9T,orW_spec,andW_spec,hZ,hA,hB,hC,List.headD_cons]
  unfold LinkMatches
  simp only [hvi]
  by_cases hpi : v.parent<i
  · by_cases hed : v.edge<m.edges.length
    · have hpr : v.parent<r.length := by omega
      have hpv : visitAt r v.parent=r[v.parent] := visitAt_eq r _ hpr
      have hev : edgeAt m v.edge=m.edges[v.edge] := edgeAt_eq m _ hed
      have hpW : pW (pairWords (ctx9 m mask r) (pairWords (ctr i) (visitWord v)))=visitWord r[v.parent] := by
        simp only [pW,cR,tV,tCtx,ctx9,firstWord_pair,secondWord_pair,q3,visitWord,nthWord_spec,ctr_length]
        exact getD_map_lt _ _ _ hpr
      have heW : eW (pairWords (ctx9 m mask r) (pairWords (ctr i) (visitWord v)))=edgeWordOf m.edges[v.edge] := by
        simp only [eW,cE,tV,tCtx,ctx9,firstWord_pair,secondWord_pair,q3,q6,visitWord,nthWord_spec,ctr_length]
        exact getD_map_lt _ _ _ hed
      rw [hpv,hev]
      generalize r[v.parent]=p at hpW
      generalize m.edges[v.edge]=E at heW
      have hc : ((corr1 (pairWords (ctx9 m mask r) (pairWords (ctr i) (visitWord v)))).headD false ||
          (corr2 (pairWords (ctx9 m mask r) (pairWords (ctr i) (visitWord v)))).headD false)=
          decide (Corresponds E p v) := by
        simp only [corr1,corr2,andW_spec,eqW_spec,e1,e2,e3,e4,e5,e6,psrc,vsrc,c9pl,c9pr,c9vf,c9vs,heW,hpW]
        simp only [tV,firstWord_pair,secondWord_pair,q1,q2,q3,q4,q5,q6,visitWord,edgeWordOf,List.headD_cons,
          idxW_spec,idxW_zero,idxW_one,ctr_length,fin_val_eq,Corresponds,Bool.decide_or,Bool.decide_and]
        try simp only [Bool.and_assoc]
      rw [hc]
      simp [hpi,hed]
    · simp [hpi,hed]
  · simp [hpi]

/-- Conjunct 10; context `pairWords mask R`, element an edge word. -/
def edEqW (w : Word) : Word := lenEq (pairWords (firstWord w) (q6 (secondWord w)))

theorem edEqW_polyTime : PolyTime edEqW :=
  polyTime_comp (g:=lenEq) lenEq_polyTime (pairWith_polyTime _ _ firstWord_polyTime (qcomp q6 _ q6_polyTime secondWord_polyTime))

def c10T : Word → Word :=
  orW (notW (fun t => RegisteredWordViews.headWord (dropCells (pairWords (firstWord (tCtx t)) (tI t)))))
    (fun t => anyWith edEqW (pairWords (tI t) (secondWord (secondWord (tCtx t)))))

theorem c10T_polyTime : PolyTime c10T :=
  orW_polyTime _ _ (notW_polyTime _ (polyTime_comp (g:=RegisteredWordViews.headWord)
    RegisteredWordViews.headWord_polyTime (polyTime_comp (g:=dropCells) dropCells_polyTime
      (pairWith_polyTime _ _ (firstWord_polyTime.comp firstWord_polyTime) tI_polyTime))))
    (polyTime_comp (g:=anyWith edEqW) (anyWith_polyTime _ edEqW_polyTime)
      (pairWith_polyTime _ _ tI_polyTime (secondWord_polyTime.comp (secondWord_polyTime.comp firstWord_polyTime))))

theorem range_any_drop (r : List Visit) (e : Nat) :
    (List.range r.length).any (fun i => decide (0<i ∧ (visitAt r i).edge=e))=
      (r.drop 1).any (fun v => v.edge==e) := by
  cases r with
  | nil => rfl
  | cons v0 rs =>
    rw [List.length_cons,range_any_succ]
    simp only [Nat.lt_irrefl,false_and,decide_false,Bool.false_or,List.drop_succ_cons,List.drop_zero]
    have h : ∀(xs : List Visit), (List.range xs.length).any (fun j => decide (0<j+1 ∧ (visitAt (v0::xs) (j+1)).edge=e))=
        xs.any (fun v => v.edge==e) := by
      intro xs
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,List.mem_range,decide_eq_true_eq,beq_iff_eq]
      constructor
      · rintro ⟨j,hj,_,he⟩
        refine ⟨xs[j],List.getElem_mem hj,?_⟩
        rw [← he,visitAt_eq (v0::xs) (j+1) (by simp; omega)]
        simp
      · rintro ⟨x,hx,he⟩
        obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
        refine ⟨j,hj,by omega,?_⟩
        rw [visitAt_eq (v0::xs) (j+1) (by simp; omega)]
        simpa using he
    exact h rs

theorem c10T_spec (mask : Word) (r : List Visit) (e : Nat) (x : Word) :
    c10T (pairWords (pairWords mask (encodeList (r.map visitWord))) (pairWords (ctr e) x))=
      [!(mask.getD e false) || (List.range r.length).any (fun i => decide (0<i ∧ (visitAt r i).edge=e))] := by
  have hs : secondWord (encodeList (r.map visitWord))=encodeList ((r.drop 1).map visitWord) := by
    cases r with
    | nil => exact (projections_malformed [] rfl).2
    | cons v rs => simp [encodeList]
  have ha : anyWith edEqW (pairWords (ctr e) (encodeList ((r.drop 1).map visitWord)))=
      [(r.drop 1).any (fun v => v.edge==e)] := by
    rw [anyWith_spec,List.any_map]
    apply congrArg (fun b => [b])
    apply congrArg (List.any (r.drop 1))
    funext v
    simp only [Function.comp,edEqW,firstWord_pair,secondWord_pair,q6,visitWord,lenEq_pair,ctr_length,
      List.headD_cons]
    by_cases h : e=v.edge
    · simp [h]
    · have h' : ¬v.edge=e := fun q => h q.symm
      simp [h,h']
  simp only [c10T,orW_spec,notW_spec,tCtx,tI,firstWord_pair,secondWord_pair,dropCells_head,hs,ha,
    List.headD_cons,range_any_drop]

/-! ### The check -/

def wN (w : Word) : Word := firstWord w
def wE (w : Word) : Word := q2 w
def wMask (w : Word) : Word := q3 w
def wR (w : Word) : Word := secondWord (secondWord (secondWord w))
def wMC (w : Word) : Word := countW (wE w)

def k1 : Word → Word := eqW wMask wMC
def k2 : Word → Word := eqW (fun w => countW (wR w)) wN
def k3 (w : Word) : Word := nonemptyWord (wR w)
def k4 : Word → Word := notW (fun w => nonemptyWord (q1 (firstWord (wR w))))
def k5 : Word → Word := notW (fun w => nonemptyWord (q2 (firstWord (wR w))))
def k6 : Word → Word := eqW (fun w => pairWords [] (countTrueW (wMask w))) wN
def k7 (w : Word) : Word := allIdxW c7T (pairWords (pairWords (wN w) (wR w)) (wR w))
def k8 (w : Word) : Word := allRangeW c8T (pairWords (wR w) (wN w))
def k9 (w : Word) : Word :=
  allIdxW c9T (pairWords (pairWords (wMask w) (pairWords (wMC w) (pairWords (wE w) (wR w)))) (wR w))
def k10 (w : Word) : Word := allIdxW c10T (pairWords (pairWords (wMask w) (wR w)) (wE w))

/-- Stage 6b: `checkRoute`, on `pairWords nC (pairWords edges (pairWords mask visits))`. -/
def checkRouteW : Word → Word :=
  andW k1 (andW k2 (andW k3 (andW k4 (andW k5 (andW k6 (andW k7 (andW k8 (andW k9 k10))))))))

theorem checkRouteW_polyTime : PolyTime checkRouteW := by
  have hN : PolyTime wN := firstWord_polyTime
  have hE : PolyTime wE := q2_polyTime
  have hM : PolyTime wMask := q3_polyTime
  have hR : PolyTime wR := s3_polyTime
  have hMC : PolyTime wMC := polyTime_comp (g:=countW) countW_polyTime hE
  have h1 : PolyTime k1 := eqW_polyTime _ _ hM hMC
  have h2 : PolyTime k2 := eqW_polyTime _ _ (polyTime_comp (g:=countW) countW_polyTime hR) hN
  have h3 : PolyTime k3 := polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime hR
  have hfR : PolyTime (fun w => firstWord (wR w)) := polyTime_comp (g:=firstWord) firstWord_polyTime hR
  have h4 : PolyTime k4 := notW_polyTime _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime
    (qcomp q1 _ q1_polyTime hfR))
  have h5 : PolyTime k5 := notW_polyTime _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime
    (qcomp q2 _ q2_polyTime hfR))
  have h6 : PolyTime k6 := eqW_polyTime _ _ (pair_const_polyTime _ _
    (polyTime_comp (g:=countTrueW) countTrueW_polyTime hM)) hN
  have h7 : PolyTime k7 := polyTime_comp (g:=allIdxW c7T) (allIdxW_polyTime _ c7T_polyTime)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ hN hR) hR)
  have h8 : PolyTime k8 := polyTime_comp (g:=allRangeW c8T) (allRangeW_polyTime _ c8T_polyTime)
    (pairWith_polyTime _ _ hR hN)
  have h9 : PolyTime k9 := polyTime_comp (g:=allIdxW c9T) (allIdxW_polyTime _ c9T_polyTime)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ hM (pairWith_polyTime _ _ hMC (pairWith_polyTime _ _ hE hR))) hR)
  have h10 : PolyTime k10 := polyTime_comp (g:=allIdxW c10T) (allIdxW_polyTime _ c10T_polyTime)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ hM hR) hE)
  exact andW_polyTime _ _ h1 (andW_polyTime _ _ h2 (andW_polyTime _ _ h3 (andW_polyTime _ _ h4
    (andW_polyTime _ _ h5 (andW_polyTime _ _ h6 (andW_polyTime _ _ h7 (andW_polyTime _ _ h8
      (andW_polyTime _ _ h9 h10))))))))

def routeInput (m : Mesh) (mask : Word) (r : List Visit) : Word :=
  pairWords (ctr m.faces.length) (pairWords (encodeList (m.edges.map edgeWordOf))
    (pairWords mask (encodeList (r.map visitWord))))

theorem ordIdx_zero (o : Order) : ordIdx o=0 ↔ o=.abc := by cases o <;> simp [ordIdx]

theorem checkRouteW_spec (m : Mesh) (mask : Word) (r : List Visit) :
    checkRouteW (routeInput m mask r)=[checkRoute m mask r] := by
  have eN : wN (routeInput m mask r)=ctr m.faces.length := by simp [wN,routeInput]
  have eE : wE (routeInput m mask r)=encodeList (m.edges.map edgeWordOf) := by simp [wE,q2,routeInput]
  have eM : wMask (routeInput m mask r)=mask := by simp [wMask,q3,routeInput]
  have eR : wR (routeInput m mask r)=encodeList (r.map visitWord) := by simp [wR,routeInput]
  have eMC : wMC (routeInput m mask r)=ctr m.edges.length := by simp [wMC,eE,countW_spec]
  have r1 : k1 (routeInput m mask r)=[decide (mask.length=m.edges.length)] := by
    simp [k1,eqW_spec,eM,eMC]
  have r2 : k2 (routeInput m mask r)=[decide (r.length=m.faces.length)] := by
    simp [k2,eqW_spec,eR,eN,countW_spec]
  have r3 : k3 (routeInput m mask r)=[decide (0<r.length)] := by
    simp only [k3,eR,nonemptyWord_spec]
    cases r <;> simp [encodeList,pairWords_ne_nil]
  have r4 : k4 (routeInput m mask r)=[decide ((visitAt r 0).source=0)] := by
    simp only [k4,notW_spec,eR,nonemptyWord_spec]
    cases r with
    | nil => simp [encodeList,(projections_malformed [] rfl).1,q1,visitAt,rootVisit]
    | cons v rs => simp [encodeList,q1,visitWord,visitAt,ctr_eq_nil]
  have r5 : k5 (routeInput m mask r)=[decide ((visitAt r 0).order=.abc)] := by
    simp only [k5,notW_spec,eR,nonemptyWord_spec]
    cases r with
    | nil => simp [encodeList,(projections_malformed [] rfl).1,(projections_malformed [] rfl).2,q2,visitAt,rootVisit]
    | cons v rs => simp [encodeList,q2,visitWord,visitAt,ctr_eq_nil,ordIdx_zero]
  have r6 : k6 (routeInput m mask r)=[decide (mask.count true+1=m.faces.length)] := by
    simp [k6,eqW_spec,eM,eN,countTrueW_spec,Complexity.pairWords_length]; omega
  have r7 : k7 (routeInput m mask r)=[(List.range r.length).all (fun i =>
      decide ((visitAt r i).source<m.faces.length ∧ sourceToOrder r (visitAt r i).source=i))] := by
    simp only [k7,eN,eR,allIdxW_spec,List.length_map]
    apply congrArg (fun b => [b])
    apply all_range_congr
    intro i hi
    rw [getD_map_lt _ _ _ hi,c7T_spec,visitAt_eq r i hi]
    simp
  have r8 : k8 (routeInput m mask r)=[(List.range m.faces.length).all (fun f =>
      decide (sourceToOrder r f<r.length ∧ (visitAt r (sourceToOrder r f)).source=f))] := by
    simp only [k8,eN,eR,allRangeW_spec]
    apply congrArg (fun b => [b])
    apply all_range_congr
    intro f _
    rw [c8_eq]
    simp [c8T,srcEq_any]
  have r9 : k9 (routeInput m mask r)=[(List.range r.length).all (fun i => decide (i=0) ||
      decide (LinkMatches m mask r i))] := by
    simp only [k9,eN,eR,eM,eE,eMC,allIdxW_spec,List.length_map]
    apply congrArg (fun b => [b])
    apply all_range_congr
    intro i hi
    rw [getD_map_lt _ _ _ hi]
    have := c9T_spec m mask r i hi
    simp only [ctx9] at this
    rw [this]
    simp
  have r10 : k10 (routeInput m mask r)=[(List.range m.edges.length).all (fun e => !(mask.getD e false) ||
      (List.range r.length).any (fun i => decide (0<i ∧ (visitAt r i).edge=e)))] := by
    simp only [k10,eM,eR,eE,allIdxW_spec,List.length_map]
    apply congrArg (fun b => [b])
    apply all_range_congr
    intro e _
    rw [c10T_spec]
    simp
  simp only [checkRouteW,andW_spec,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,List.headD_cons]
  simp only [checkRoute,Bool.and_assoc]

/-! ### Traversal followed by `checkRoute` -/

def routeCheckW (w : Word) : Word :=
  checkRouteW (pairWords (firstWord w) (pairWords (firstWord (secondWord w))
    (pairWords (secondWord (secondWord w)) (traversalW w))))

theorem routeCheckW_polyTime : PolyTime routeCheckW :=
  polyTime_comp (g:=checkRouteW) checkRouteW_polyTime (pairWith_polyTime _ _ firstWord_polyTime
    (pairWith_polyTime _ _ q2_polyTime (pairWith_polyTime _ _ s2_polyTime traversalW_polyTime)))

theorem routeCheckW_spec (m : Mesh) (mask : Word) :
    routeCheckW (pairWords (ctr m.faces.length) (pairWords (encodeList (m.edges.map edgeWordOf)) mask))=
      [checkRoute m mask (traversal m mask)] := by
  simp only [routeCheckW,firstWord_pair,secondWord_pair,traversalW_spec]
  exact checkRouteW_spec m mask (traversal m mask)

end ConvexUnfolding.SectionG.RouteCheck
