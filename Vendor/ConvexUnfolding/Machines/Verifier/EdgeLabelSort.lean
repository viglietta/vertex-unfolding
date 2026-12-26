module

public import ConvexUnfolding.Machines.Verifier.EdgeWordTools
public import ConvexUnfolding.Machines.SupportingPlaneProgram
public import ConvexUnfolding.Machines.Arithmetic.RegisteredBinarySubtract
public import ConvexUnfolding.Input.HullEdgeIncidence

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Sorted unique edge labels

Input format: `encodeList fws`, where each facet word `w` is read as the facet
label `facetVal w = ⟨value a, value b, value c⟩` with
`a = firstWord w`, `b = firstWord (secondWord w)`, `c = secondWord (secondWord w)`
(so `pairWords a (pairWords b c)` for binary labels `a b c`; labels need not be
trimmed). Output format: `encodeList zs`, each edge word read as
`edgeVal z = (value (firstWord z), value (secondWord z))`.

Proved here:
* `edgeLabels_eq` (pure list lemma): the original
  `BinaryTarget.edgeLabels fs = (unique (edgeOccurrences fs)).mergeSort edgeLE`
  equals the left fold `fs.foldl insFacet []` that inserts the three edges of
  every facet into a strictly increasing list. The proof uses that the result of
  `List.mergeSort` is sorted (`List.pairwise_mergeSort`) and a permutation
  (`List.mergeSort_perm`) and that sorted permutations under the antisymmetric
  `edgeLE` are equal (`List.Perm.eq_of_pairwise`). It is an equality of lists,
  not only of sorted permutations.
* `edgeLabelsWord_polyTime : PolyTime edgeLabelsWord` on every input word.
* `edgeLabelsWord_spec`: for every list of facet words `fws` there are words
  `zs` with `edgeLabelsWord (encodeList fws) = encodeList zs` and
  `zs.map edgeVal = BinaryTarget.edgeLabels (fws.map facetVal)`.

All loops are registered folds; every loop step is a `guardWord`, which gives
the all-input growth bound, and the meaning proofs show that the guard passes
on well-formed states.
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.EdgeLabelSort

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionG.EdgeWordTools
open ConvexUnfolding.BinaryTarget (FacetLabel EdgeLabel edgeOccurrences unique edgeLE edgeLabels)

set_option linter.unusedSimpArgs false

/-! ### The strict lexicographic order and insertion into sorted lists -/

def edgeLT (e f : EdgeLabel) : Bool :=
  decide (e.1<f.1) || (decide (e.1=f.1) && decide (e.2<f.2))

theorem edgeLT_iff (e f : EdgeLabel) : edgeLT e f=true ↔ e.1<f.1 ∨ (e.1=f.1 ∧ e.2<f.2) := by
  simp [edgeLT]

theorem edgeLT_irrefl (e : EdgeLabel) : edgeLT e e=false := by simp [edgeLT]

theorem edgeLT_trans {a b c : EdgeLabel} (h1 : edgeLT a b=true) (h2 : edgeLT b c=true) :
    edgeLT a c=true := by
  rw [edgeLT_iff] at *; omega

theorem edgeLT_total (a b : EdgeLabel) (h1 : ¬edgeLT a b=true) (h2 : a≠b) : edgeLT b a=true := by
  rcases a with ⟨a1,a2⟩
  rcases b with ⟨b1,b2⟩
  rw [edgeLT_iff] at *
  simp only [ne_eq,Prod.mk.injEq] at h2
  simp only at h1 ⊢
  omega

/-- Insertion with a pending flag, mirroring the registered one-pass scan. -/
def insRec (e : EdgeLabel) : Bool → List EdgeLabel → List EdgeLabel
  | true, [] => [e]
  | false, [] => []
  | true, y::ys => if edgeLT e y=true then e::y::insRec e false ys
      else if e=y then y::insRec e false ys else y::insRec e true ys
  | false, y::ys => y::insRec e false ys

theorem insRec_false (e : EdgeLabel) (ys : List EdgeLabel) : insRec e false ys=ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [insRec,ih]

theorem insRec_mem (e : EdgeLabel) (ys : List EdgeLabel) (x : EdgeLabel) :
    x∈insRec e true ys ↔ x=e ∨ x∈ys := by
  induction ys with
  | nil => simp [insRec]
  | cons y ys ih =>
    simp only [insRec]
    split
    · simp [insRec_false]
    · split
      · next h => subst h; simp [insRec_false]
      · simp only [List.mem_cons,ih]
        exact or_left_comm

abbrev Strict (L : List EdgeLabel) : Prop := L.Pairwise (fun a b => edgeLT a b=true)

theorem insRec_sorted (e : EdgeLabel) : ∀ys : List EdgeLabel, Strict ys → Strict (insRec e true ys)
  | [], _ => by simp [insRec]
  | y::ys, h => by
    have h := List.pairwise_cons.mp h
    simp only [insRec]
    split
    · next hlt =>
      rw [insRec_false]
      refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨h.1,h.2⟩⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hlt
      · exact edgeLT_trans hlt (h.1 x hx)
    · split
      · next _ hey => subst hey; rw [insRec_false]; exact List.pairwise_cons.mpr h
      · next hlt hne =>
        refine List.pairwise_cons.mpr ⟨?_,insRec_sorted e ys h.2⟩
        intro x hx
        rw [insRec_mem] at hx
        rcases hx with rfl | hx
        · exact edgeLT_total _ _ hlt hne
        · exact h.1 x hx

def insFacet (L : List EdgeLabel) (f : FacetLabel) : List EdgeLabel :=
  insRec (f.b,f.c) true (insRec (f.a,f.c) true (insRec (f.a,f.b) true L))

theorem edgeOccurrences_cons (f : FacetLabel) (fs : List FacetLabel) :
    edgeOccurrences (f::fs)=(f.a,f.b)::(f.a,f.c)::(f.b,f.c)::edgeOccurrences fs := by
  simp [edgeOccurrences,List.flatMap_cons]

theorem foldl_insFacet : ∀(fs : List FacetLabel) (L : List EdgeLabel), Strict L →
    Strict (fs.foldl insFacet L) ∧
      ∀x, x∈fs.foldl insFacet L ↔ x∈L ∨ x∈edgeOccurrences fs
  | [], L, h => ⟨h,by simp [edgeOccurrences]⟩
  | f::fs, L, h => by
    have h1 : Strict (insFacet L f) :=
      insRec_sorted _ _ (insRec_sorted _ _ (insRec_sorted _ _ h))
    obtain ⟨hs,hm⟩ := foldl_insFacet fs (insFacet L f) h1
    refine ⟨hs,fun x => ?_⟩
    rw [List.foldl_cons,hm,edgeOccurrences_cons]
    simp only [insFacet,insRec_mem,List.mem_cons]
    constructor
    · rintro ((h|h|h|h)|h) <;> simp_all
    · rintro (h|h|h|h|h) <;> simp_all

theorem unique_nodup {α : Type} [DecidableEq α] (as : List α) : (unique as).Nodup := by
  induction as with
  | nil => simp [unique]
  | cons a as ih =>
    by_cases h : a∈as
    · simp only [unique,h,ite_true]; exact ih
    · simp only [unique,h,ite_false]
      exact List.nodup_cons.mpr ⟨by rwa [BinaryTarget.mem_unique],ih⟩

/-- The original sorted edge-label list is the insertion fold, as lists. -/
theorem edgeLabels_eq (fs : List FacetLabel) : edgeLabels fs=fs.foldl insFacet [] := by
  obtain ⟨hs,hm⟩ := foldl_insFacet fs [] List.Pairwise.nil
  have hle : ∀a b : EdgeLabel, edgeLT a b=true → edgeLE a b=true := by
    intro a b h
    simp only [edgeLT_iff] at h
    simp only [edgeLE,decide_eq_true_eq]
    omega
  have hnd : (fs.foldl insFacet []).Nodup := hs.imp (fun {a b} h hab => by
    subst hab; simp [edgeLT_irrefl] at h)
  unfold edgeLabels
  apply List.Perm.eq_of_pairwise (le:=fun a b => edgeLE a b=true)
  · intro a b _ _ h1 h2
    rcases a with ⟨a1,a2⟩
    rcases b with ⟨b1,b2⟩
    simp only [edgeLE,decide_eq_true_eq] at h1 h2
    simp only [Prod.mk.injEq]
    omega
  · apply List.pairwise_mergeSort
    · intro a b c h1 h2
      simp only [edgeLE,decide_eq_true_eq] at *
      omega
    · intro a b
      simp only [edgeLE,Bool.or_eq_true,decide_eq_true_eq]
      omega
  · exact hs.imp (fun {a b} h => hle a b h)
  · refine (List.mergeSort_perm _ _).trans ?_
    apply (List.perm_ext_iff_of_nodup (unique_nodup _) hnd).mpr
    intro x
    rw [BinaryTarget.mem_unique,hm]
    simp

/-! ### Word readings and registered comparisons -/

def edgeVal (w : Word) : EdgeLabel := (value (firstWord w),value (secondWord w))

def facetVal (w : Word) : FacetLabel :=
  ⟨value (firstWord w),value (firstWord (secondWord w)),value (secondWord (secondWord w))⟩

theorem compareWord_pair (a b : Word) : compareWord (pairWords a b)=[decide (value a<value b)] := by
  simp [compareWord,less_eq_decide]

/-- `[value a = value b]` on `pairWords a b`. -/
def eqLab : Word → Word :=
  combine (fun x y => !x && !y) compareWord (fun w => compareWord (pairWith secondWord firstWord w))

theorem eqLab_pair (a b : Word) : eqLab (pairWords a b)=[decide (value a=value b)] := by
  simp only [eqLab,combine_spec,compareWord_pair,pairWith,firstWord_pair,secondWord_pair,
    List.headD_cons]
  by_cases h : value a=value b
  · simp [h]
  · by_cases h1 : value a<value b <;> simp [h,h1] <;> omega

theorem eqLab_polyTime : PolyTime eqLab :=
  combine_polyTime _ _ _ compareWord_polyTime
    (polyTime_comp (g:=compareWord) compareWord_polyTime
      (pairWith_polyTime _ _ secondWord_polyTime firstWord_polyTime))

def p11 (w : Word) : Word := firstWord (firstWord w)
def p12 (w : Word) : Word := secondWord (firstWord w)
def p21 (w : Word) : Word := firstWord (secondWord w)
def p22 (w : Word) : Word := secondWord (secondWord w)

theorem p11_polyTime : PolyTime p11 := firstWord_polyTime.comp firstWord_polyTime
theorem p12_polyTime : PolyTime p12 := secondWord_polyTime.comp firstWord_polyTime
theorem p21_polyTime : PolyTime p21 := firstWord_polyTime.comp secondWord_polyTime
theorem p22_polyTime : PolyTime p22 := secondWord_polyTime.comp secondWord_polyTime

/-- `[edgeLT (edgeVal e) (edgeVal y)]` on `pairWords e y`. -/
def edgeLtW : Word → Word :=
  combine (· || ·) (fun w => compareWord (pairWith p11 p21 w))
    (combine (· && ·) (fun w => eqLab (pairWith p11 p21 w))
      (fun w => compareWord (pairWith p12 p22 w)))

theorem edgeLtW_pair (e y : Word) : edgeLtW (pairWords e y)=[edgeLT (edgeVal e) (edgeVal y)] := by
  simp [edgeLtW,combine_spec,compareWord_pair,eqLab_pair,pairWith,p11,p12,p21,p22,edgeLT,edgeVal] <;> rfl

theorem edgeLtW_polyTime : PolyTime edgeLtW :=
  combine_polyTime _ _ _
    (polyTime_comp (g:=compareWord) compareWord_polyTime (pairWith_polyTime _ _ p11_polyTime p21_polyTime))
    (combine_polyTime _ _ _
      (polyTime_comp (g:=eqLab) eqLab_polyTime (pairWith_polyTime _ _ p11_polyTime p21_polyTime))
      (polyTime_comp (g:=compareWord) compareWord_polyTime (pairWith_polyTime _ _ p12_polyTime p22_polyTime)))

/-- `[edgeVal e = edgeVal y]` on `pairWords e y`. -/
def edgeEqW : Word → Word :=
  combine (· && ·) (fun w => eqLab (pairWith p11 p21 w)) (fun w => eqLab (pairWith p12 p22 w))

theorem edgeEqW_pair (e y : Word) : edgeEqW (pairWords e y)=[decide (edgeVal e=edgeVal y)] := by
  simp [edgeEqW,combine_spec,eqLab_pair,pairWith,p11,p12,p21,p22,edgeVal,Prod.mk.injEq]

theorem edgeEqW_polyTime : PolyTime edgeEqW :=
  combine_polyTime _ _ _
    (polyTime_comp (g:=eqLab) eqLab_polyTime (pairWith_polyTime _ _ p11_polyTime p21_polyTime))
    (polyTime_comp (g:=eqLab) eqLab_polyTime (pairWith_polyTime _ _ p12_polyTime p22_polyTime))

/-! ### One registered insertion pass

State: `pairWords (pairWords [pending] e) out`; the scanned element is `y`. -/

def stFlag (w : Word) : Word := firstWord (firstWord (firstWord w))
def stE (w : Word) : Word := secondWord (firstWord (firstWord w))
def stOut (w : Word) : Word := secondWord (firstWord w)

theorem stFlag_polyTime : PolyTime stFlag := firstWord_polyTime.comp p11_polyTime
theorem stE_polyTime : PolyTime stE := secondWord_polyTime.comp p11_polyTime
theorem stOut_polyTime : PolyTime stOut := p12_polyTime

def insCmp (w : Word) : Word := pairWords (stE w) (secondWord w)

theorem insCmp_polyTime : PolyTime insCmp := pairWith_polyTime _ _ stE_polyTime secondWord_polyTime

def insC1 : Word → Word := combine (· && ·) stFlag (fun w => edgeLtW (insCmp w))
def insC2 : Word → Word := combine (· && ·) stFlag (fun w => edgeEqW (insCmp w))

def insO1 (w : Word) : Word :=
  pairWords (pairWords [false] []) (appendWord (pairWords (stOut w)
    (pairWords (stE w) (pairWords (secondWord w) []))))
def insO2 (w : Word) : Word :=
  pairWords (pairWords [false] []) (appendWord (pairWords (stOut w) (pairWords (secondWord w) [])))
def insO3 (w : Word) : Word :=
  pairWords (firstWord (firstWord w)) (appendWord (pairWords (stOut w) (pairWords (secondWord w) [])))

def insStep : Word → Word := condWord insC1 insO1 (condWord insC2 insO2 insO3)

def insBound (w : Word) : Word := pairWords (secondWord w) (pairWords [] (firstWord w))

def insStepG : Word → Word := guardWord insStep insBound firstWord

theorem tailOne_polyTime (f : Word → Word) (hf : PolyTime f) : PolyTime (fun w => pairWords (f w) []) :=
  pairWith_polyTime _ _ hf RegisteredBooleanWords.emptyWord_polyTime

theorem insStep_polyTime : PolyTime insStep := by
  have hc1 : PolyTime insC1 := combine_polyTime _ _ _ stFlag_polyTime
    (polyTime_comp (g:=edgeLtW) edgeLtW_polyTime insCmp_polyTime)
  have hc2 : PolyTime insC2 := combine_polyTime _ _ _ stFlag_polyTime
    (polyTime_comp (g:=edgeEqW) edgeEqW_polyTime insCmp_polyTime)
  have hy : PolyTime (fun w => pairWords (secondWord w) []) := tailOne_polyTime _ secondWord_polyTime
  have happ : PolyTime (fun w => appendWord (pairWords (stOut w) (pairWords (secondWord w) []))) :=
    polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime _ _ stOut_polyTime hy)
  have h1 : PolyTime insO1 :=
    pair_const_polyTime _ _ (polyTime_comp (g:=appendWord) appendWord_polyTime
      (pairWith_polyTime _ _ stOut_polyTime (pairWith_polyTime _ _ stE_polyTime hy)))
  have h2 : PolyTime insO2 := pair_const_polyTime _ _ happ
  have h3 : PolyTime insO3 := pairWith_polyTime _ _ p11_polyTime happ
  exact condWord_polyTime _ _ _ hc1 h1 (condWord_polyTime _ _ _ hc2 h2 h3)

theorem insStepG_polyTime : PolyTime insStepG :=
  guardWord_polyTime _ _ _ insStep_polyTime
    (pairWith_polyTime _ _ secondWord_polyTime (pair_const_polyTime _ _ firstWord_polyTime))
    firstWord_polyTime

theorem insStepG_growth (acc x : Word) :
    (insStepG (pairWords acc x)).length≤acc.length+2*x.length+2 := by
  have h := guardWord_length insStep insBound firstWord (pairWords acc x)
  simp only [insBound,firstWord_pair,secondWord_pair,Complexity.pairWords_length,
    List.length_nil] at h
  unfold insStepG
  omega

/-- Finish: append the still pending element. -/
def finishW : Word → Word :=
  condWord (fun s => firstWord (firstWord s))
    (fun s => appendWord (pairWords (secondWord s) (pairWords (secondWord (firstWord s)) [])))
    secondWord

theorem finishW_polyTime : PolyTime finishW :=
  condWord_polyTime _ _ _ p11_polyTime
    (polyTime_comp (g:=appendWord) appendWord_polyTime
      (pairWith_polyTime _ _ secondWord_polyTime (tailOne_polyTime _ p12_polyTime)))
    secondWord_polyTime

def insInit (w : Word) : Word := pairWords (pairWords [true] (firstWord w)) []

/-- Insert the edge word `e` into the encoded list: input `pairWords e list`. -/
def insW (w : Word) : Word :=
  finishW (foldWord insStepG (pairWith insInit secondWord w))

theorem insW_polyTime : PolyTime insW := by
  have hf := foldWord_polyTime insStepG insStepG_polyTime 2 2 insStepG_growth
  have hi : PolyTime insInit :=
    pairWith_polyTime _ _ (pair_const_polyTime _ _ firstWord_polyTime) RegisteredBooleanWords.emptyWord_polyTime
  exact polyTime_comp (g:=finishW) finishW_polyTime
    (polyTime_comp (g:=foldWord insStepG) hf (pairWith_polyTime _ _ hi secondWord_polyTime))

/-! ### Meaning of the insertion pass -/

/-- The word-list semantics of the pass; the kept representative of an equal
element is the one already in the list. -/
def insLW (e : Word) : Bool → List Word → List Word
  | true, [] => [e]
  | false, [] => []
  | true, y::ys => if edgeLT (edgeVal e) (edgeVal y)=true then e::y::insLW e false ys
      else if edgeVal e=edgeVal y then y::insLW e false ys else y::insLW e true ys
  | false, y::ys => y::insLW e false ys

theorem insLW_val (e : Word) : ∀(p : Bool) (ys : List Word),
    (insLW e p ys).map edgeVal=insRec (edgeVal e) p (ys.map edgeVal)
  | true, [] => rfl
  | false, [] => rfl
  | true, y::ys => by
    simp only [insLW,List.map_cons,insRec]
    split
    · simp [insLW_val e false ys]
    · split <;> simp [insLW_val e false ys,insLW_val e true ys]
  | false, y::ys => by simp [insLW,insRec,insLW_val e false ys]

theorem insLW_false (e : Word) : ∀ys : List Word, insLW e false ys=ys
  | [] => rfl
  | y::ys => by simp [insLW,insLW_false e ys]

theorem encodeList_length_append (xs ys : List Word) :
    (encodeList (xs++ys)).length=(encodeList xs).length+(encodeList ys).length := by
  rw [encodeList_append,List.length_append]

theorem insLW_length (e : Word) : ∀(p : Bool) (ys : List Word),
    (encodeList (insLW e p ys)).length≤(encodeList ys).length+2*e.length+1
  | true, [] => by simp [insLW,encodeList,Complexity.pairWords_length]
  | false, [] => by simp [insLW,encodeList]
  | true, y::ys => by
    simp only [insLW]
    have h1 := insLW_length e true ys
    split
    · simp only [encodeList,Complexity.pairWords_length,insLW_false] at *; omega
    · split <;> simp only [encodeList,Complexity.pairWords_length,insLW_false] at * <;> omega
  | false, y::ys => by
    have h0 := insLW_length e false ys
    simp only [insLW,encodeList,Complexity.pairWords_length] at *; omega

def stW (p : Bool) (e : Word) (out : List Word) : Word :=
  pairWords (pairWords [p] (if p then e else [])) (encodeList out)

def insNext (p : Bool) (e : Word) (out : List Word) (y : Word) : Word :=
  if p then
    (if edgeLT (edgeVal e) (edgeVal y)=true then stW false e (out++[e,y])
     else if edgeVal e=edgeVal y then stW false e (out++[y]) else stW true e (out++[y]))
  else stW false e (out++[y])

theorem insStep_spec (p : Bool) (e : Word) (out : List Word) (y : Word) :
    insStep (pairWords (stW p e out) y)=insNext p e out y := by
  have hA : encodeList (out++[e,y])=encodeList out++pairWords e (pairWords y []) := by
    rw [encodeList_append]; rfl
  have hB : encodeList (out++[y])=encodeList out++pairWords y [] := encodeList_snoc out y
  cases p
  · simp [insStep,insNext,stW,condWord_spec,insC1,insC2,insO3,combine_spec,stFlag,stOut,hB]
  · by_cases h1 : edgeLT (edgeVal e) (edgeVal y)=true
    · simp [insStep,insNext,stW,condWord_spec,insC1,insO1,combine_spec,stFlag,stE,stOut,insCmp,
        edgeLtW_pair,h1,hA]
    · by_cases h2 : edgeVal e=edgeVal y
      · simp [insStep,insNext,stW,condWord_spec,insC1,insC2,insO2,combine_spec,stFlag,stE,stOut,
          insCmp,edgeLtW_pair,edgeEqW_pair,h2,hB,edgeLT_irrefl]
      · simp [insStep,insNext,stW,condWord_spec,insC1,insC2,insO3,combine_spec,stFlag,stE,stOut,
          insCmp,edgeLtW_pair,edgeEqW_pair,h1,h2,hB]

theorem insNext_length (p : Bool) (e : Word) (out : List Word) (y : Word) :
    (insNext p e out y).length≤(insBound (pairWords (stW p e out) y)).length := by
  have hA := encodeList_length_append out [e,y]
  have hB := encodeList_length_append out [y]
  simp only [encodeList,Complexity.pairWords_length,List.length_nil] at hA hB
  unfold insNext insBound
  cases p <;> simp only [firstWord_pair,secondWord_pair,stW,Complexity.pairWords_length,
    List.length_cons,List.length_nil,ite_true,ite_false,Bool.false_eq_true]
  · simp only [Complexity.pairWords_length,List.length_cons,List.length_nil,hB]; omega
  · split
    · simp only [Complexity.pairWords_length,List.length_cons,List.length_nil,hA]; omega
    · split <;> (simp only [Complexity.pairWords_length,List.length_cons,List.length_nil,hB]; omega)

theorem insStepG_spec (p : Bool) (e : Word) (out : List Word) (y : Word) :
    insStepG (pairWords (stW p e out) y)=insNext p e out y := by
  unfold insStepG
  rw [guardWord_eq _ _ _ _ (by rw [insStep_spec]; exact insNext_length p e out y),insStep_spec]

theorem insFold (e : Word) : ∀(ys : List Word) (p : Bool) (out : List Word),
    finishW (ys.foldl (fun a x => insStepG (pairWords a x)) (stW p e out))=
      encodeList (out++insLW e p ys)
  | [], p, out => by
    cases p
    · simp [finishW,condWord_spec,stW,insLW]
    · simp [finishW,condWord_spec,stW,insLW,encodeList_snoc]
  | y::ys, p, out => by
    rw [List.foldl_cons,insStepG_spec]
    cases p
    · simp only [insNext,Bool.false_eq_true,ite_false]
      rw [insFold e ys false (out++[y])]
      simp [insLW]
    · simp only [insNext,ite_true]
      split
      · next h => rw [insFold e ys false (out++[e,y])]; simp [insLW,h]
      · next h =>
        split
        · next h2 => rw [insFold e ys false (out++[y])]; simp [insLW,h2,edgeLT_irrefl]
        · next h2 => rw [insFold e ys true (out++[y])]; simp [insLW,h,h2]

theorem insW_spec (e : Word) (ys : List Word) :
    insW (pairWords e (encodeList ys))=encodeList (insLW e true ys) := by
  have h := insFold e ys true []
  simp only [stW,ite_true,encodeList,List.nil_append] at h
  simp only [insW,pairWith,insInit,firstWord_pair,secondWord_pair,foldWord_spec]
  exact h

/-! ### The facet fold -/

def fA (w : Word) : Word := firstWord (secondWord w)
def fB (w : Word) : Word := firstWord (secondWord (secondWord w))
def fC (w : Word) : Word := secondWord (secondWord (secondWord w))

theorem fA_polyTime : PolyTime fA := p21_polyTime
theorem fB_polyTime : PolyTime fB := firstWord_polyTime.comp p22_polyTime
theorem fC_polyTime : PolyTime fC := secondWord_polyTime.comp p22_polyTime

def facetL1 (w : Word) : Word := insW (pairWords (pairWords (fA w) (fB w)) (firstWord w))
def facetL2 (w : Word) : Word := insW (pairWords (pairWords (fA w) (fC w)) (facetL1 w))
def facetStep (w : Word) : Word := insW (pairWords (pairWords (fB w) (fC w)) (facetL2 w))

def facetBound (w : Word) : Word :=
  pairWords (secondWord w) (pairWords (secondWord w) (pairWords (secondWord w)
    (pairWords [false,false,false] (firstWord w))))

def facetStepG : Word → Word := guardWord facetStep facetBound firstWord

theorem facetStep_polyTime : PolyTime facetStep := by
  have h1 : PolyTime facetL1 := polyTime_comp (g:=insW) insW_polyTime
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ fA_polyTime fB_polyTime) firstWord_polyTime)
  have h2 : PolyTime facetL2 := polyTime_comp (g:=insW) insW_polyTime
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ fA_polyTime fC_polyTime) h1)
  exact polyTime_comp (g:=insW) insW_polyTime
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ fB_polyTime fC_polyTime) h2)

theorem facetStepG_polyTime : PolyTime facetStepG :=
  guardWord_polyTime _ _ _ facetStep_polyTime
    (pairWith_polyTime _ _ secondWord_polyTime (pairWith_polyTime _ _ secondWord_polyTime
      (pairWith_polyTime _ _ secondWord_polyTime (pair_const_polyTime _ _ firstWord_polyTime))))
    firstWord_polyTime

theorem facetStepG_growth (acc x : Word) :
    (facetStepG (pairWords acc x)).length≤acc.length+6*x.length+10 := by
  have h := guardWord_length facetStep facetBound firstWord (pairWords acc x)
  simp only [facetBound,firstWord_pair,secondWord_pair,Complexity.pairWords_length,
    List.length_cons,List.length_nil] at h
  unfold facetStepG
  omega

def edgeAB (f : Word) : Word := pairWords (firstWord f) (firstWord (secondWord f))
def edgeAC (f : Word) : Word := pairWords (firstWord f) (secondWord (secondWord f))
def edgeBC (f : Word) : Word := pairWords (firstWord (secondWord f)) (secondWord (secondWord f))

def insFacetW (zs : List Word) (f : Word) : List Word :=
  insLW (edgeBC f) true (insLW (edgeAC f) true (insLW (edgeAB f) true zs))

theorem facetStepG_spec (zs : List Word) (f : Word) :
    facetStepG (pairWords (encodeList zs) f)=encodeList (insFacetW zs f) := by
  have hs : facetStep (pairWords (encodeList zs) f)=encodeList (insFacetW zs f) := by
    simp only [facetStep,facetL2,facetL1,fA,fB,fC,firstWord_pair,secondWord_pair,insW_spec,insFacetW,
      edgeAB,edgeAC,edgeBC]
  unfold facetStepG
  rw [guardWord_eq _ _ _ _ ?_,hs]
  rw [hs]
  have l1 := insLW_length (edgeAB f) true zs
  have l2 := insLW_length (edgeAC f) true (insLW (edgeAB f) true zs)
  have l3 := insLW_length (edgeBC f) true (insLW (edgeAC f) true (insLW (edgeAB f) true zs))
  have q1 := pair_lengths f
  have q2 := pair_lengths (secondWord f)
  simp only [edgeAB,edgeAC,edgeBC,Complexity.pairWords_length] at l1 l2 l3
  simp only [insFacetW,facetBound,firstWord_pair,secondWord_pair,Complexity.pairWords_length,
    List.length_cons,List.length_nil,edgeAB,edgeAC,edgeBC]
  omega

theorem insFacetW_val (zs : List Word) (f : Word) :
    (insFacetW zs f).map edgeVal=insFacet (zs.map edgeVal) (facetVal f) := by
  simp [insFacetW,insFacet,insLW_val,edgeAB,edgeAC,edgeBC,edgeVal,facetVal]

theorem facetFold : ∀(fws zs : List Word), ∃zs' : List Word,
    fws.foldl (fun a x => facetStepG (pairWords a x)) (encodeList zs)=encodeList zs' ∧
      zs'.map edgeVal=(fws.map facetVal).foldl insFacet (zs.map edgeVal)
  | [], zs => ⟨zs,rfl,rfl⟩
  | f::fws, zs => by
    obtain ⟨zs',h1,h2⟩ := facetFold fws (insFacetW zs f)
    refine ⟨zs',?_,?_⟩
    · rw [List.foldl_cons,facetStepG_spec]; exact h1
    · rw [h2,insFacetW_val]; rfl

/-! ### The stage program -/

/-- Sorted unique edge labels of an encoded facet-word list. -/
def edgeLabelsWord (w : Word) : Word :=
  foldWord facetStepG (pairWith (constWord []) (fun w => w) w)

theorem edgeLabelsWord_polyTime : PolyTime edgeLabelsWord :=
  polyTime_comp (g:=foldWord facetStepG)
    (foldWord_polyTime facetStepG facetStepG_polyTime 6 10 facetStepG_growth)
    (pairWith_polyTime _ _ (constWord_polyTime []) polyTime_id)

theorem edgeLabelsWord_spec (fws : List Word) : ∃zs : List Word,
    edgeLabelsWord (encodeList fws)=encodeList zs ∧
      zs.map edgeVal=edgeLabels (fws.map facetVal) := by
  obtain ⟨zs,h1,h2⟩ := facetFold fws []
  refine ⟨zs,?_,?_⟩
  · simp only [edgeLabelsWord,pairWith,constWord,foldWord_spec]
    exact h1
  · rw [h2,edgeLabels_eq]; rfl

end ConvexUnfolding.SectionG.EdgeLabelSort
