module

public import ConvexUnfolding.Machines.Verifier.EdgeLabelSort
public import ConvexUnfolding.Input.HullVertices

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Incidence, `makeEdge` and `mapPartial`

Input format: `encodeList fws`, facet words read by `EdgeLabelSort.facetVal`.
Output format of `edgesWord`: `pairWords [ok] (encodeList edgeWords)`. An edge
record `MaskAdapter.Edge` is written `edgeWordOf E`, six counter words (natural
numbers in unary as `List.replicate n false`, the convention of
`RegisteredListFold.nthWord`):
`pairWords face0 (pairWords face1 (pairWords left0 (pairWords right0 (pairWords left1 right1))))`.

Proved here, with the unchanged `BinaryTarget.incident`, `makeEdge`,
`mapPartial` and `edgeLabels`:
* `idxs_fold_inv`: an online scan with three counters and two stored facet
  words computes the number of incident facets, the first two incident indices
  and the two facets (pure list lemma).
* `incident_eq_idxs`: `incident (fws.map facetVal) e` is that index list.
* `makeEdgeW_polyTime`, `makeEdgeW_spec`: the registered `makeEdgeW` on
  `pairWords e (encodeList fws)` gives first field `[(makeEdge fs (edgeVal e)).isSome]`
  and, on success, second field `edgeWordOf E`.
* `edgesWord_polyTime : PolyTime edgesWord` on every input word.
* `edgesWord_spec`: with `fs = fws.map facetVal`, if
  `mapPartial (makeEdge fs) (edgeLabels fs) = none` then
  `firstWord (edgesWord (encodeList fws)) = [false]`, and if it is `some es` then
  `edgesWord (encodeList fws) = pairWords [true] (encodeList (es.map edgeWordOf))`.

The edge-list fold carries the facet list as a fixed context; its step can add a
record whose size is proportional to that context, so its time bound uses
`EdgeWordTools.foldWord_polyTime_ctx`. Every step is guarded (`guardWord`).
-/

@[expose] public section
namespace ConvexUnfolding.SectionG.EdgeRecords

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionG.EdgeWordTools
open ConvexUnfolding.SectionG.EdgeLabelSort
open ConvexUnfolding.BinaryTarget (FacetLabel EdgeLabel containsVertex localCorner incident makeEdge
  mapPartial edgeLabels)

set_option linter.unusedSimpArgs false

/-! ### Counter words -/

/-- The canonical counter word of `n`. -/
def ctr (n : Nat) : Word := List.replicate n false

@[simp] theorem ctr_length (n : Nat) : (ctr n).length=n := by simp [ctr]

theorem pairWords_nil_ctr (n : Nat) : pairWords [] (ctr n)=ctr (n+1) := by
  simp [pairWords,ctr,List.replicate_succ]

theorem ctr_eq_nil (n : Nat) : ctr n=[] ↔ n=0 := by
  cases n <;> simp [ctr,List.replicate_succ]

/-! ### The online two-index scan (pure list lemma) -/

def idxs (P : Word → Bool) (xs : List Word) : List Nat :=
  (List.range xs.length).filter (fun i => P (xs.getD i []))

theorem getD_snoc_left {α : Type} (xs : List α) (x d : α) (i : Nat) (h : i<xs.length) :
    (xs++[x]).getD i d=xs.getD i d := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]

theorem getD_snoc_length {α : Type} (xs : List α) (x d : α) : (xs++[x]).getD xs.length d=x := by
  simp [List.getD_eq_getElem?_getD]

theorem idxs_snoc (P : Word → Bool) (xs : List Word) (x : Word) :
    idxs P (xs++[x])=idxs P xs++(if P x then [xs.length] else []) := by
  unfold idxs
  rw [List.length_append,List.length_singleton,List.range_succ,List.filter_append]
  congr 1
  · apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [getD_snoc_left _ _ _ _ hi]
  · cases h : P x <;> simp [List.filter_cons,getD_snoc_length,h]

theorem idxs_lt (P : Word → Bool) (xs : List Word) (i : Nat) (h : i∈idxs P xs) : i<xs.length := by
  simp only [idxs,List.mem_filter,List.mem_range] at h
  exact h.1

/-- One step of the scan: count, first index, second index, first and second facet. -/
def mkStep (P : Word → Bool) (s : Nat × Nat × Nat × Word × Word) (x : Word) :
    Nat × Nat × Nat × Word × Word :=
  (if P x=true then s.1+1 else s.1,
   if s.1=0 ∧ P x=false then s.2.1+1 else s.2.1,
   if s.1=0 ∨ (s.1=1 ∧ P x=false) then s.2.2.1+1 else s.2.2.1,
   if s.1=0 ∧ P x=true then x else s.2.2.2.1,
   if s.1=1 ∧ P x=true then x else s.2.2.2.2)

def Inv (P : Word → Bool) (xs : List Word) (s : Nat × Nat × Nat × Word × Word) : Prop :=
  s.1=(idxs P xs).length ∧
  s.2.1=(if (idxs P xs).length=0 then xs.length else (idxs P xs).getD 0 0) ∧
  s.2.2.1=(if (idxs P xs).length≤1 then xs.length else (idxs P xs).getD 1 0) ∧
  s.2.2.2.1=(if (idxs P xs).length=0 then [] else xs.getD ((idxs P xs).getD 0 0) []) ∧
  s.2.2.2.2=(if (idxs P xs).length≤1 then [] else xs.getD ((idxs P xs).getD 1 0) [])

theorem inv_step (P : Word → Bool) (xs : List Word) (x : Word) (s : Nat × Nat × Nat × Word × Word)
    (h : Inv P xs s) : Inv P (xs++[x]) (mkStep P s x) := by
  obtain ⟨c,i1,i2,r1,r2⟩ := s
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  simp only at h1 h2 h3 h4 h5
  have hlt := idxs_lt P xs
  unfold Inv
  rw [idxs_snoc]
  generalize hI : idxs P xs=I at *
  subst h1 h2 h3 h4 h5
  match I, hlt with
  | [], _ =>
    cases hx : P x <;> simp [mkStep,hx,getD_snoc_length]
  | [i], hl =>
    have hi : i<xs.length := hl i (by simp)
    cases hx : P x <;> simp [mkStep,hx,getD_snoc_left _ _ _ _ hi,getD_snoc_length,
      List.getElem?_append_left hi]
  | i::j::rest, hl =>
    have hi : i<xs.length := hl i (by simp)
    have hj : j<xs.length := hl j (by simp)
    cases hx : P x <;> simp [mkStep,hx,getD_snoc_left _ _ _ _ hi,getD_snoc_left _ _ _ _ hj,
      List.getElem?_append_left hi,List.getElem?_append_left hj]

theorem inv_nil (P : Word → Bool) : Inv P [] (0,0,0,[],[]) := by
  simp [Inv,idxs]

theorem idxs_fold_inv (P : Word → Bool) (xs : List Word) :
    Inv P xs (xs.foldl (mkStep P) (0,0,0,[],[])) := by
  have h : ∀ys : List Word, Inv P ys.reverse (ys.reverse.foldl (mkStep P) (0,0,0,[],[])) := by
    intro ys
    induction ys with
    | nil => exact inv_nil P
    | cons y ys ih =>
      rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact inv_step P _ y _ ih
  simpa using h xs.reverse

theorem inv_bounds (P : Word → Bool) (xs : List Word) (s : Nat × Nat × Nat × Word × Word)
    (h : Inv P xs s) : s.2.1≤xs.length ∧ s.2.2.1≤xs.length := by
  obtain ⟨_,h2,h3,_,_⟩ := h
  have hlt := idxs_lt P xs
  generalize idxs P xs=I at *
  rw [h2,h3]
  match I, hlt with
  | [], _ => simp
  | [i], hl => have := hl i (by simp); simp; omega
  | i::j::rest, hl =>
    have := hl i (by simp)
    have := hl j (by simp)
    simp; omega

/-! ### Incidence as the scan predicate -/

def matchB (e x : Word) : Bool :=
  containsVertex (facetVal x) (edgeVal e).1 && containsVertex (facetVal x) (edgeVal e).2

theorem facetVal_nil : facetVal []=⟨0,0,0⟩ := by
  simp [facetVal,(projections_malformed [] rfl).1,(projections_malformed [] rfl).2,value]

@[simp] theorem optionMap_facetVal (o : Option Word) :
    (Option.map facetVal o).getD ⟨0,0,0⟩=facetVal (o.getD []) := by
  cases o <;> simp [facetVal_nil]

theorem getD_map_facetVal (fws : List Word) (i : Nat) :
    (fws.map facetVal).getD i ⟨0,0,0⟩=facetVal (fws.getD i []) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases fws[i]? <;> simp [facetVal_nil]

theorem incident_eq_idxs (fws : List Word) (e : Word) :
    incident (fws.map facetVal) (edgeVal e)=idxs (matchB e) fws := by
  unfold incident idxs
  rw [List.length_map]
  apply List.filter_congr
  intro i _
  simp only [getD_map_facetVal,matchB]

/-! ### The registered scan step -/

/-- `[v ∈ {a,b,c}]` on `pairWords v facet`. -/
def containsW : Word → Word :=
  combine (· || ·) (fun w => eqLab (pairWith firstWord p21 w))
    (combine (· || ·) (fun w => eqLab (pairWith firstWord (fun w => firstWord (p22 w)) w))
      (fun w => eqLab (pairWith firstWord (fun w => secondWord (p22 w)) w)))

theorem containsW_pair (v f : Word) :
    containsW (pairWords v f)=[containsVertex (facetVal f) (value v)] := by
  simp only [containsW,combine_spec,pairWith,eqLab_pair,firstWord_pair,secondWord_pair,p21,p22,
    List.headD_cons,containsVertex,facetVal]
  congr 1

theorem containsW_polyTime : PolyTime containsW :=
  combine_polyTime _ _ _ (polyTime_comp (g:=eqLab) eqLab_polyTime (pairWith_polyTime _ _ firstWord_polyTime p21_polyTime))
    (combine_polyTime _ _ _
      (polyTime_comp (g:=eqLab) eqLab_polyTime (pairWith_polyTime _ _ firstWord_polyTime
        (firstWord_polyTime.comp p22_polyTime)))
      (polyTime_comp (g:=eqLab) eqLab_polyTime (pairWith_polyTime _ _ firstWord_polyTime
        (secondWord_polyTime.comp p22_polyTime))))

/-- `[matchB e x]` on `pairWords e x`. -/
def matchW : Word → Word :=
  combine (· && ·) (fun w => containsW (pairWith p11 secondWord w))
    (fun w => containsW (pairWith p12 secondWord w))

theorem matchW_pair (e x : Word) : matchW (pairWords e x)=[matchB e x] := by
  simp [matchW,combine_spec,pairWith,containsW_pair,p11,p12,matchB,edgeVal]

theorem matchW_polyTime : PolyTime matchW :=
  combine_polyTime _ _ _
    (polyTime_comp (g:=containsW) containsW_polyTime (pairWith_polyTime _ _ p11_polyTime secondWord_polyTime))
    (polyTime_comp (g:=containsW) containsW_polyTime (pairWith_polyTime _ _ p12_polyTime secondWord_polyTime))

/-- Scan state: `pairWords e (pairWords cnt (pairWords i1 (pairWords i2 (pairWords r1 r2))))`. -/
def scanState (e : Word) (s : Nat × Nat × Nat × Word × Word) : Word :=
  pairWords e (pairWords (ctr s.1) (pairWords (ctr s.2.1) (pairWords (ctr s.2.2.1)
    (pairWords s.2.2.2.1 s.2.2.2.2))))

def sData (w : Word) : Word := p12 w
def sX (w : Word) : Word := secondWord w
def sCnt (w : Word) : Word := firstWord (sData w)
def sI1 (w : Word) : Word := firstWord (secondWord (sData w))
def sI2 (w : Word) : Word := firstWord (secondWord (secondWord (sData w)))
def sR1 (w : Word) : Word := firstWord (secondWord (secondWord (secondWord (sData w))))
def sR2 (w : Word) : Word := secondWord (secondWord (secondWord (secondWord (sData w))))

theorem sCnt_polyTime : PolyTime sCnt := firstWord_polyTime.comp p12_polyTime
theorem sI1_polyTime : PolyTime sI1 := firstWord_polyTime.comp (secondWord_polyTime.comp p12_polyTime)
theorem sI2_polyTime : PolyTime sI2 :=
  firstWord_polyTime.comp (secondWord_polyTime.comp (secondWord_polyTime.comp p12_polyTime))
theorem sR1_polyTime : PolyTime sR1 :=
  firstWord_polyTime.comp (secondWord_polyTime.comp (secondWord_polyTime.comp
    (secondWord_polyTime.comp p12_polyTime)))
theorem sR2_polyTime : PolyTime sR2 :=
  secondWord_polyTime.comp (secondWord_polyTime.comp (secondWord_polyTime.comp
    (secondWord_polyTime.comp p12_polyTime)))

def sMt (w : Word) : Word := matchW (pairWith p11 sX w)
def sZero : Word → Word := combine (fun a _ => !a) (fun w => nonemptyWord (sCnt w)) RegisteredBooleanWords.emptyWord
def sOne (w : Word) : Word := lenEq (pairWords (sCnt w) [false])

theorem sMt_polyTime : PolyTime sMt :=
  polyTime_comp (g:=matchW) matchW_polyTime (pairWith_polyTime _ _ p11_polyTime secondWord_polyTime)
theorem sZero_polyTime : PolyTime sZero :=
  combine_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime sCnt_polyTime)
    RegisteredBooleanWords.emptyWord_polyTime
theorem sOne_polyTime : PolyTime sOne :=
  polyTime_comp (g:=lenEq) lenEq_polyTime
    (pairWith_polyTime _ _ sCnt_polyTime (constWord_polyTime [false]))

def sCnt' : Word → Word := condWord sMt (succWord sCnt) sCnt
def sI1' : Word → Word := condWord (combine (fun a b => a && !b) sZero sMt) (succWord sI1) sI1
def sI2' : Word → Word :=
  condWord (combine (· || ·) sZero (combine (fun a b => a && !b) sOne sMt)) (succWord sI2) sI2
def sR1' : Word → Word := condWord (combine (· && ·) sZero sMt) sX sR1
def sR2' : Word → Word := condWord (combine (· && ·) sOne sMt) sX sR2

def scanData : Word → Word := pairWith sCnt' (pairWith sI1' (pairWith sI2' (pairWith sR1' sR2')))

def scanBound (w : Word) : Word :=
  pairWords (sX w) (pairWords (sX w) (pairWords [false,false,false] (sData w)))

def scanStep : Word → Word := pairWith p11 (guardWord scanData scanBound sData)

theorem scanData_polyTime : PolyTime scanData := by
  have h1 : PolyTime sCnt' := condWord_polyTime _ _ _ sMt_polyTime (succWord_polyTime _ sCnt_polyTime) sCnt_polyTime
  have h2 : PolyTime sI1' := condWord_polyTime _ _ _ (combine_polyTime _ _ _ sZero_polyTime sMt_polyTime)
    (succWord_polyTime _ sI1_polyTime) sI1_polyTime
  have h3 : PolyTime sI2' := condWord_polyTime _ _ _ (combine_polyTime _ _ _ sZero_polyTime
    (combine_polyTime _ _ _ sOne_polyTime sMt_polyTime)) (succWord_polyTime _ sI2_polyTime) sI2_polyTime
  have h4 : PolyTime sR1' := condWord_polyTime _ _ _ (combine_polyTime _ _ _ sZero_polyTime sMt_polyTime)
    secondWord_polyTime sR1_polyTime
  have h5 : PolyTime sR2' := condWord_polyTime _ _ _ (combine_polyTime _ _ _ sOne_polyTime sMt_polyTime)
    secondWord_polyTime sR2_polyTime
  exact pairWith_polyTime _ _ h1 (pairWith_polyTime _ _ h2 (pairWith_polyTime _ _ h3 (pairWith_polyTime _ _ h4 h5)))

theorem scanStep_polyTime : PolyTime scanStep :=
  pairWith_polyTime _ _ p11_polyTime (guardWord_polyTime _ _ _ scanData_polyTime
    (pairWith_polyTime _ _ secondWord_polyTime (pairWith_polyTime _ _ secondWord_polyTime
      (pair_const_polyTime _ _ p12_polyTime))) p12_polyTime)

theorem scanStep_growth (acc x : Word) :
    (scanStep (pairWords acc x)).length≤acc.length+4*x.length+11 := by
  have h := guardWord_length scanData scanBound sData (pairWords acc x)
  have hp := pair_lengths acc
  simp only [scanBound,sData,sX,p12,firstWord_pair,secondWord_pair,Complexity.pairWords_length,
    List.length_cons,List.length_nil] at h
  simp only [scanStep,pairWith,p11,p12,sData,firstWord_pair,Complexity.pairWords_length] at h ⊢
  omega

theorem scanData_spec (e : Word) (s : Nat × Nat × Nat × Word × Word) (x : Word) :
    scanData (pairWords (scanState e s) x)=secondWord (scanState e (mkStep (matchB e) s x)) := by
  obtain ⟨c,i1,i2,r1,r2⟩ := s
  have hz : sZero (pairWords (scanState e (c,i1,i2,r1,r2)) x)=[decide (c=0)] := by
    simp [sZero,combine_spec,nonemptyWord_spec,sCnt,sData,p12,scanState,ctr_eq_nil]
  have ho : sOne (pairWords (scanState e (c,i1,i2,r1,r2)) x)=[decide (c=1)] := by
    simp [sOne,lenEq_pair,sCnt,sData,p12,scanState]
  have hm : sMt (pairWords (scanState e (c,i1,i2,r1,r2)) x)=[matchB e x] := by
    simp [sMt,pairWith,matchW_pair,p11,sX,scanState]
  simp only [scanData,pairWith,sCnt',sI1',sI2',sR1',sR2',condWord_spec,combine_spec,hz,ho,hm,
    succWord,mkStep]
  simp only [scanState,sCnt,sI1,sI2,sR1,sR2,sX,sData,p12,firstWord_pair,secondWord_pair,pairWords_nil_ctr,
    List.headD_cons]
  rcases (by omega : c=0 ∨ c=1 ∨ 2≤c) with h | h | h
  · subst h; cases hx : matchB e x <;> simp
  · subst h; cases hx : matchB e x <;> simp
  · have h0 : c≠0 := by omega
    have h1 : c≠1 := by omega
    cases hx : matchB e x <;> simp [h0,h1]

theorem mkStep_length (P : Word → Bool) (s : Nat × Nat × Nat × Word × Word) (x : Word) :
    (mkStep P s x).2.2.2.1.length≤s.2.2.2.1.length+x.length ∧
      (mkStep P s x).2.2.2.2.length≤s.2.2.2.2.length+x.length := by
  simp only [mkStep]
  constructor
  · split <;> simp
  · split <;> simp

theorem scanStep_spec (e : Word) (s : Nat × Nat × Nat × Word × Word) (x : Word) :
    scanStep (pairWords (scanState e s) x)=scanState e (mkStep (matchB e) s x) := by
  have hd := scanData_spec e s x
  have hlen : (scanData (pairWords (scanState e s) x)).length≤
      (scanBound (pairWords (scanState e s) x)).length := by
    rw [hd]
    obtain ⟨l1,l2⟩ := mkStep_length (matchB e) s x
    have c1 : (mkStep (matchB e) s x).1≤s.1+1 := by simp only [mkStep]; split <;> omega
    have c2 : (mkStep (matchB e) s x).2.1≤s.2.1+1 := by simp only [mkStep]; split <;> omega
    have c3 : (mkStep (matchB e) s x).2.2.1≤s.2.2.1+1 := by simp only [mkStep]; split <;> omega
    simp only [scanState,scanBound,sX,sData,p12,firstWord_pair,secondWord_pair,
      Complexity.pairWords_length,ctr_length,List.length_cons,List.length_nil]
    omega
  simp only [scanStep,pairWith,guardWord_eq _ _ _ _ hlen,hd]
  simp [p11,scanState]

theorem scanFold (e : Word) : ∀(xs : List Word) (s : Nat × Nat × Nat × Word × Word),
    xs.foldl (fun a x => scanStep (pairWords a x)) (scanState e s)=scanState e (xs.foldl (mkStep (matchB e)) s)
  | [], _ => rfl
  | x::xs, s => by rw [List.foldl_cons,scanStep_spec,scanFold e xs]; rfl

/-! ### `makeEdge` -/

/-- Local corner counter: `[]`, `[false]` or `[false,false]`, on `pairWords v facet`. -/
def cornerW : Word → Word :=
  condWord (fun w => eqLab (pairWith firstWord p21 w)) (constWord [])
    (condWord (fun w => eqLab (pairWith firstWord (fun w => firstWord (p22 w)) w)) (constWord [false])
      (constWord [false,false]))

theorem cornerW_polyTime : PolyTime cornerW :=
  condWord_polyTime _ _ _ (polyTime_comp (g:=eqLab) eqLab_polyTime (pairWith_polyTime _ _ firstWord_polyTime p21_polyTime))
    (constWord_polyTime _)
    (condWord_polyTime _ _ _ (polyTime_comp (g:=eqLab) eqLab_polyTime (pairWith_polyTime _ _ firstWord_polyTime
      (firstWord_polyTime.comp p22_polyTime))) (constWord_polyTime _) (constWord_polyTime _))

theorem cornerW_pair (v f : Word) : cornerW (pairWords v f)=ctr (localCorner (facetVal f) (value v)).val := by
  simp only [cornerW,condWord_spec,pairWith,eqLab_pair,firstWord_pair,secondWord_pair,p21,p22,
    List.headD_cons,localCorner,facetVal,constWord]
  by_cases h1 : value v=value (firstWord f)
  · simp [h1,ctr]
  · by_cases h2 : value v=value (firstWord (secondWord f))
    · have h3 : ¬value (firstWord (secondWord f))=value (firstWord f) := fun h => h1 (h2.trans h)
      simp [h1,h2,h3,ctr]
    · simp [h1,h2,ctr]

/-- Final state to `pairWords [cnt = 2] record`. -/
def fE (s : Word) : Word := firstWord s
def fCnt (s : Word) : Word := firstWord (secondWord s)
def fI1 (s : Word) : Word := firstWord (secondWord (secondWord s))
def fI2 (s : Word) : Word := firstWord (secondWord (secondWord (secondWord s)))
def fR1 (s : Word) : Word := firstWord (secondWord (secondWord (secondWord (secondWord s))))
def fR2 (s : Word) : Word := secondWord (secondWord (secondWord (secondWord (secondWord s))))

def edgeFinish (s : Word) : Word :=
  pairWords (lenEq (pairWords (fCnt s) [false,false]))
    (pairWords (fI1 s) (pairWords (fI2 s)
      (pairWords (cornerW (pairWords (firstWord (fE s)) (fR1 s)))
        (pairWords (cornerW (pairWords (secondWord (fE s)) (fR1 s)))
          (pairWords (cornerW (pairWords (firstWord (fE s)) (fR2 s)))
            (cornerW (pairWords (secondWord (fE s)) (fR2 s))))))))

theorem edgeFinish_polyTime : PolyTime edgeFinish := by
  have s1 : PolyTime (fun s => secondWord s) := secondWord_polyTime
  have s2 : PolyTime (fun s => secondWord (secondWord s)) := secondWord_polyTime.comp s1
  have s3 : PolyTime (fun s => secondWord (secondWord (secondWord s))) := secondWord_polyTime.comp s2
  have s4 : PolyTime (fun s => secondWord (secondWord (secondWord (secondWord s)))) := secondWord_polyTime.comp s3
  have hR1 : PolyTime fR1 := firstWord_polyTime.comp s4
  have hR2 : PolyTime fR2 := secondWord_polyTime.comp s4
  have hc : ∀g h : Word → Word, PolyTime g → PolyTime h →
      PolyTime (fun s => cornerW (pairWords (g s) (h s))) :=
    fun g h hg hh => polyTime_comp (g:=cornerW) cornerW_polyTime (pairWith_polyTime _ _ hg hh)
  have e1 : PolyTime (fun s => firstWord (fE s)) := firstWord_polyTime.comp firstWord_polyTime
  have e2 : PolyTime (fun s => secondWord (fE s)) := secondWord_polyTime.comp firstWord_polyTime
  exact pairWith_polyTime _ _
    (polyTime_comp (g:=lenEq) lenEq_polyTime (pairWith_polyTime _ _ (firstWord_polyTime.comp s1)
      (constWord_polyTime _)))
    (pairWith_polyTime _ _ (firstWord_polyTime.comp s2) (pairWith_polyTime _ _ (firstWord_polyTime.comp s3)
      (pairWith_polyTime _ _ (hc _ _ e1 hR1) (pairWith_polyTime _ _ (hc _ _ e2 hR1)
        (pairWith_polyTime _ _ (hc _ _ e1 hR2) (hc _ _ e2 hR2))))))

def scanInit (w : Word) : Word := pairWords (firstWord w) (pairWords [] (pairWords [] (pairWords [] (pairWords [] []))))

/-- `makeEdge` on `pairWords edgeWord (encodeList facetWords)`. -/
def makeEdgeW (w : Word) : Word := edgeFinish (foldWord scanStep (pairWith scanInit secondWord w))

theorem makeEdgeW_polyTime : PolyTime makeEdgeW :=
  polyTime_comp (g:=edgeFinish) edgeFinish_polyTime
    (polyTime_comp (g:=foldWord scanStep) (foldWord_polyTime scanStep scanStep_polyTime 4 11 scanStep_growth)
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime _)) secondWord_polyTime))

def edgeWordOf (E : MaskAdapter.Edge) : Word :=
  pairWords (ctr E.face0) (pairWords (ctr E.face1) (pairWords (ctr E.left0.val)
    (pairWords (ctr E.right0.val) (pairWords (ctr E.left1.val) (ctr E.right1.val)))))

theorem makeEdgeW_state (e : Word) (fws : List Word) :
    makeEdgeW (pairWords e (encodeList fws))=
      edgeFinish (scanState e (fws.foldl (mkStep (matchB e)) (0,0,0,[],[]))) := by
  simp only [makeEdgeW,pairWith,scanInit,firstWord_pair,secondWord_pair,foldWord_spec]
  rw [← scanFold e fws (0,0,0,[],[])]
  rfl

theorem makeEdgeW_spec (e : Word) (fws : List Word) :
    firstWord (makeEdgeW (pairWords e (encodeList fws)))=
        [(makeEdge (fws.map facetVal) (edgeVal e)).isSome] ∧
      ∀E, makeEdge (fws.map facetVal) (edgeVal e)=some E →
        secondWord (makeEdgeW (pairWords e (encodeList fws)))=edgeWordOf E := by
  rw [makeEdgeW_state]
  have hinv := idxs_fold_inv (matchB e) fws
  generalize fws.foldl (mkStep (matchB e)) (0,0,0,[],[])=s at *
  obtain ⟨c,i1,i2,r1,r2⟩ := s
  obtain ⟨h1,h2,h3,h4,h5⟩ := hinv
  simp only at h1 h2 h3 h4 h5
  have hlt := idxs_lt (matchB e) fws
  unfold makeEdge
  rw [incident_eq_idxs]
  generalize idxs (matchB e) fws=I at *
  subst h1 h2 h3 h4 h5
  match I, hlt with
  | [], _ => simp [edgeFinish,fCnt,scanState,lenEq_pair]
  | [i], _ => simp [edgeFinish,fCnt,scanState,lenEq_pair]
  | [i,j], _ =>
    refine ⟨by simp [edgeFinish,fCnt,scanState,lenEq_pair],?_⟩
    intro E hE
    simp only [Option.some.injEq] at hE
    subst hE
    simp [edgeFinish,fE,fI1,fI2,fR1,fR2,scanState,cornerW_pair,edgeWordOf,getD_map_facetVal,edgeVal]
  | i::j::k::rest, _ =>
    simp [edgeFinish,fCnt,scanState,lenEq_pair]

theorem makeEdgeW_length (e : Word) (fws : List Word) :
    (secondWord (makeEdgeW (pairWords e (encodeList fws)))).length≤4*fws.length+19 := by
  rw [makeEdgeW_state]
  have hb := inv_bounds (matchB e) fws _ (idxs_fold_inv (matchB e) fws)
  generalize fws.foldl (mkStep (matchB e)) (0,0,0,[],[])=s at *
  obtain ⟨c,i1,i2,r1,r2⟩ := s
  simp only at hb
  have hc : ∀v f, (cornerW (pairWords v f)).length≤2 := by
    intro v f
    rw [cornerW_pair]
    simp only [ctr_length]
    omega
  simp only [edgeFinish,fI1,fI2,fR1,fR2,fE,scanState,secondWord_pair,firstWord_pair,
    Complexity.pairWords_length,ctr_length]
  have := hc (firstWord e) r1
  have := hc (secondWord e) r1
  have := hc (firstWord e) r2
  have := hc (secondWord e) r2
  omega

/-! ### `mapPartial` over the sorted edge labels -/

theorem mapPartial_some {α β : Type} (f : α → Option β) :
    ∀(as : List α) (bs : List β), mapPartial f as=some bs →
      as.all (fun a => (f a).isSome)=true ∧ bs=as.filterMap f
  | [], bs, h => by simp only [mapPartial,Option.some.injEq] at h; subst h; simp
  | a::as, bs, h => by
    unfold mapPartial at h
    obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨h1,h2⟩ := mapPartial_some f as rest hr
    simp [hb,h1,h2,List.filterMap_cons]

theorem mapPartial_none {α β : Type} (f : α → Option β) :
    ∀as : List α, mapPartial f as=none → as.all (fun a => (f a).isSome)=false
  | [], h => by simp [mapPartial] at h
  | a::as, h => by
    unfold mapPartial at h
    cases hfa : f a with
    | none => simp [hfa]
    | some b =>
      cases hr : mapPartial f as with
      | none => simp [hfa,mapPartial_none f as hr]
      | some rest => simp [hfa,hr] at h

/-- Edge-list fold state: `pairWords facetList (pairWords [ok] out)`. -/
def mpMe (w : Word) : Word := makeEdgeW (pairWith secondWord p11 w)
def mpOk : Word → Word := combine (· && ·) (fun w => firstWord (p12 w)) (fun w => firstWord (mpMe w))
def mpOut (w : Word) : Word :=
  appendWord (pairWords (secondWord (p12 w)) (pairWords (secondWord (mpMe w)) []))
def mpData : Word → Word := pairWith mpOk mpOut

def mpPad : Word := List.replicate 20 false

def mpBound (w : Word) : Word :=
  pairWords mpPad (pairWords (p11 w) (pairWords (p11 w) (pairWords (p11 w) (pairWords (p11 w) (p12 w)))))

def mpStep : Word → Word := pairWith p11 (guardWord mpData mpBound p12)

theorem mpMe_polyTime : PolyTime mpMe :=
  polyTime_comp (g:=makeEdgeW) makeEdgeW_polyTime (pairWith_polyTime _ _ secondWord_polyTime p11_polyTime)

theorem mpStep_polyTime : PolyTime mpStep := by
  have hok : PolyTime mpOk := combine_polyTime _ _ _
    (polyTime_comp (g:=firstWord) (f:=p12) firstWord_polyTime p12_polyTime)
    (polyTime_comp (g:=firstWord) (f:=mpMe) firstWord_polyTime mpMe_polyTime)
  have hout : PolyTime mpOut := polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime _ _ (polyTime_comp (g:=secondWord) (f:=p12) secondWord_polyTime p12_polyTime)
      (tailOne_polyTime _ (polyTime_comp (g:=secondWord) (f:=mpMe) secondWord_polyTime mpMe_polyTime)))
  have hB : PolyTime mpBound := pair_const_polyTime _ _
    (pairWith_polyTime _ _ p11_polyTime (pairWith_polyTime _ _ p11_polyTime (pairWith_polyTime _ _ p11_polyTime
      (pairWith_polyTime _ _ p11_polyTime p12_polyTime))))
  exact pairWith_polyTime _ _ p11_polyTime
    (guardWord_polyTime _ _ _ (pairWith_polyTime _ _ hok hout) hB p12_polyTime)

theorem mpStep_ctx (acc x : Word) : firstWord (mpStep (pairWords acc x))=firstWord acc := by
  simp [mpStep,pairWith,p11]

theorem mpStep_growth (acc x : Word) :
    (mpStep (pairWords acc x)).length≤acc.length+0*x.length+8*(firstWord acc).length+46 := by
  have h := guardWord_length mpData mpBound p12 (pairWords acc x)
  have hp := pair_lengths acc
  simp only [mpBound,mpPad,p11,p12,firstWord_pair,Complexity.pairWords_length,List.length_replicate] at h
  simp only [mpStep,pairWith,p11,p12,firstWord_pair,Complexity.pairWords_length] at h ⊢
  omega

def mpState (ctx : Word) (ok : Bool) (out : List Word) : Word :=
  pairWords ctx (pairWords [ok] (encodeList out))

theorem mpStep_spec (fws : List Word) (ok : Bool) (out : List Word) (z : Word) :
    mpStep (pairWords (mpState (encodeList fws) ok out) z)=
      mpState (encodeList fws) (ok && (makeEdge (fws.map facetVal) (edgeVal z)).isSome)
        (out++[secondWord (makeEdgeW (pairWords z (encodeList fws)))]) := by
  have hme : mpMe (pairWords (mpState (encodeList fws) ok out) z)=makeEdgeW (pairWords z (encodeList fws)) := by
    simp [mpMe,pairWith,p11,mpState]
  have hd : mpData (pairWords (mpState (encodeList fws) ok out) z)=
      pairWords [ok && (makeEdge (fws.map facetVal) (edgeVal z)).isSome]
        (encodeList (out++[secondWord (makeEdgeW (pairWords z (encodeList fws)))])) := by
    simp only [mpData,pairWith,mpOk,mpOut,combine_spec,hme,(makeEdgeW_spec z fws).1]
    simp [p12,mpState,encodeList_snoc]
  have hlen : (mpData (pairWords (mpState (encodeList fws) ok out) z)).length≤
      (mpBound (pairWords (mpState (encodeList fws) ok out) z)).length := by
    rw [hd]
    have h1 := makeEdgeW_length z fws
    have h2 := encodeList_length fws
    have h3 := encodeList_length_append out [secondWord (makeEdgeW (pairWords z (encodeList fws)))]
    simp only [encodeList,Complexity.pairWords_length,List.length_nil] at h3
    simp only [mpBound,mpPad,p11,p12,mpState,firstWord_pair,secondWord_pair,Complexity.pairWords_length,
      List.length_replicate,List.length_cons,List.length_nil,h3]
    omega
  simp only [mpStep,pairWith,guardWord_eq _ _ _ _ hlen,hd]
  simp [p11,mpState]

theorem mpFold (fws : List Word) : ∀(zs : List Word) (ok : Bool) (out : List Word),
    zs.foldl (fun a x => mpStep (pairWords a x)) (mpState (encodeList fws) ok out)=
      mpState (encodeList fws) (ok && zs.all (fun z => (makeEdge (fws.map facetVal) (edgeVal z)).isSome))
        (out++zs.map (fun z => secondWord (makeEdgeW (pairWords z (encodeList fws)))))
  | [], ok, out => by simp
  | z::zs, ok, out => by
    rw [List.foldl_cons,mpStep_spec,mpFold fws zs]
    simp [Bool.and_assoc]

theorem mp_out_eq (fws : List Word) : ∀zs : List Word,
    zs.all (fun z => (makeEdge (fws.map facetVal) (edgeVal z)).isSome)=true →
      zs.map (fun z => secondWord (makeEdgeW (pairWords z (encodeList fws))))=
        ((zs.map edgeVal).filterMap (makeEdge (fws.map facetVal))).map edgeWordOf
  | [], _ => rfl
  | z::zs, h => by
    simp only [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨h1,h2⟩ := h
    obtain ⟨E,hE⟩ := Option.isSome_iff_exists.mp h1
    simp only [List.map_cons,List.filterMap_cons,hE]
    rw [(makeEdgeW_spec z fws).2 E hE,mp_out_eq fws zs h2]

/-! ### The stage-4 program -/

def edgesInit (w : Word) : Word := pairWords w (pairWords [true] [])

/-- Stage 4: from `encodeList facetWords` to `pairWords [ok] (encodeList edgeWords)`. -/
def edgesWord (w : Word) : Word :=
  secondWord (foldWord mpStep (pairWith edgesInit EdgeLabelSort.edgeLabelsWord w))

theorem edgesWord_polyTime : PolyTime edgesWord :=
  polyTime_comp (g:=secondWord) secondWord_polyTime
    (polyTime_comp (g:=foldWord mpStep)
      (foldWord_polyTime_ctx mpStep mpStep_polyTime 0 8 46 mpStep_ctx mpStep_growth)
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ polyTime_id (constWord_polyTime _))
        EdgeLabelSort.edgeLabelsWord_polyTime))

theorem edgesWord_eval (fws : List Word) : ∃zs : List Word,
    zs.map edgeVal=edgeLabels (fws.map facetVal) ∧
    edgesWord (encodeList fws)=
      pairWords [zs.all (fun z => (makeEdge (fws.map facetVal) (edgeVal z)).isSome)]
        (encodeList (zs.map (fun z => secondWord (makeEdgeW (pairWords z (encodeList fws)))))) := by
  obtain ⟨zs,hz,hv⟩ := EdgeLabelSort.edgeLabelsWord_spec fws
  refine ⟨zs,hv,?_⟩
  have h := mpFold fws zs true []
  simp only [mpState,encodeList,Bool.true_and,List.nil_append] at h
  simp only [edgesWord,pairWith,edgesInit,hz,foldWord_spec]
  rw [h]
  simp

/-- Exact meaning of stage 4 against the unchanged `mapPartial (makeEdge fs) (edgeLabels fs)`. -/
theorem edgesWord_spec (fws : List Word) :
    (mapPartial (makeEdge (fws.map facetVal)) (edgeLabels (fws.map facetVal))=none →
      firstWord (edgesWord (encodeList fws))=[false]) ∧
    (∀es, mapPartial (makeEdge (fws.map facetVal)) (edgeLabels (fws.map facetVal))=some es →
      edgesWord (encodeList fws)=pairWords [true] (encodeList (es.map edgeWordOf))) := by
  obtain ⟨zs,hv,he⟩ := edgesWord_eval fws
  have hall : zs.all (fun z => (makeEdge (fws.map facetVal) (edgeVal z)).isSome)=
      (zs.map edgeVal).all (fun a => (makeEdge (fws.map facetVal) a).isSome) := by
    rw [List.all_map]; rfl
  constructor
  · intro hn
    rw [he,firstWord_pair,hall]
    rw [← hv] at hn
    rw [mapPartial_none _ _ hn]
  · intro es hs
    rw [← hv] at hs
    obtain ⟨h1,h2⟩ := mapPartial_some _ _ _ hs
    rw [he,hall,h1,mp_out_eq fws zs (by rw [hall]; exact h1),h2]

end ConvexUnfolding.SectionG.EdgeRecords
