module

public import ConvexUnfolding.Nets.Registered.Tools

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered face labels `SourceReferenceSplice.fullLabels N`

Module `ConvexUnfolding.Nets.Registered.Labels`.

`fullLabels n = splice (fixedLabels n) (SourceRows.labels 2 285 n)`, i.e.

* the first source label (`(0,1,2)` if `n = 0`, `(2,0,285)` otherwise),
* the 561 retained upper reference faces `referenceArray[1..561]` relabelled by `sourceShift n`,
* the remaining source labels `(1,2,285) :: labels 285 286 (n-1)` (none if `n = 0`),
* the 1236 lower reference faces `referenceArray[562..]` relabelled by `sourceShift n`.

`labelsW` produces the four parts and concatenates them (`encodeList_append`):
the two fixed parts by `Reg.mapWith` of a registered `sourceShift` over constant encoded lists,
the source part by a registered loop that appends two label records per round
(`iterateWord_polyTime_of_counter`).

**Input convention (interface change, see the design notes).** the design notes §5's
`LabelsSpec` (binary `N`, every word) is unsatisfiable together with `PolyTime` (its output has
more than `value nw` entries). This module takes `N` in **unary**: `N = |u|` for every input
word `u`. An adapter `labelsBW` for a binary `N` is also given; it is correct whenever
`value nw ≤ |nw|`.

Proved (all `PolyTime` on every input word):
* `labelsW_polyTime`, **`labelsW_spec : LabelsSpecUnary labelsW`**, i.e.
  `∀ u, ∃ lws, labelsW u = encodeList lws ∧ ListRel LabelRep lws (fullLabels u.length)`;
* `labelsBW_polyTime`, `labelsBW_spec : LabelsSpecBounded labelsBW`
  (`∀ nw, value nw ≤ nw.length → …fullLabels (value nw)`).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg3

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredWordViews (tailWord tailWord_polyTime)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList nonemptyWord nonemptyWord_spec
  nonemptyWord_polyTime)
open ConvexUnfolding.SectionF.SignedRationalField (totalOf totalOf_polyTime totalOf_spec total_value
  lessOf lessOf_spec lessOf_polyTime)
open ConvexUnfolding.SectionI.Reg (ListRel LabelRep natBits natBits_value lenW lenW_value
  lenW_polyTime succW succW_value succW_length succW_polyTime decW decW_value decW_length decW_polyTime
  mapWith mapWith_spec mapWith_polyTime unaryClampW unaryClampW_spec unaryClampW_polyTime)
open ConvexUnfolding.SectionC.HistoryPlan (Labels mapLabels)
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)

/-- Specification with a unary `N` (every input word; `N = |u|`). -/
def LabelsSpecUnary (labelsW : Word → Word) : Prop :=
  ∀u : Word, ∃lws, labelsW u=encodeList lws ∧
    ListRel LabelRep lws (SectionD.SourceReferenceSplice.fullLabels u.length)

/-- Specification with a binary `N`, for words whose value is at most their length. -/
def LabelsSpecBounded (labelsW : Word → Word) : Prop :=
  ∀nw : Word, value nw≤nw.length → ∃lws, labelsW nw=encodeList lws ∧
    ListRel LabelRep lws (SectionD.SourceReferenceSplice.fullLabels (value nw))

/-! ## Label words -/

/-- A label word `pairWords a (pairWords b c)`. -/
def labW (a b c : Word) : Word := pairWords a (pairWords b c)

/-- The label word of a fixed label triple. -/
def labOf (q : Labels) : Word := labW (natBits q.1) (natBits q.2.1) (natBits q.2.2)

theorem labOf_rep (q : Labels) : LabelRep (labOf q) q :=
  ⟨_,_,_,rfl,natBits_value _,natBits_value _,natBits_value _⟩

/-! ## The relabelled fixed faces -/

/-- `sourceShift n` of one component: input `pairWords nw labelWord`. -/
def shC (sel : Word → Word) : Word → Word :=
  condWord (lessOf sel (constWord (natBits 285))) sel (totalOf sel firstWord)

theorem shC_polyTime (sel : Word → Word) (h : PolyTime sel) : PolyTime (shC sel) :=
  condWord_polyTime _ _ _ (lessOf_polyTime _ _ h (constWord_polyTime _)) h
    (totalOf_polyTime _ _ h firstWord_polyTime)

theorem shC_value (sel : Word → Word) (a : Word) :
    value (shC sel a)=sourceShift (value (firstWord a)) (value (sel a)) := by
  rw [shC,condWord_spec,lessOf_spec]
  simp only [constWord,natBits_value,List.headD_cons,sourceShift]
  by_cases h : value (sel a)<285
  · simp [h]
  · simp [h,totalOf_spec,total_value]

def c1 (a : Word) : Word := firstWord (secondWord a)
def c2 (a : Word) : Word := firstWord (secondWord (secondWord a))
def c3 (a : Word) : Word := secondWord (secondWord (secondWord a))

/-- Relabel one label word by `sourceShift (value nw)`; input `pairWords nw labelWord`. -/
def shiftLab : Word → Word := pairWith (shC c1) (pairWith (shC c2) (shC c3))

theorem shiftLab_polyTime : PolyTime shiftLab :=
  pairWith_polyTime _ _ (shC_polyTime _ (firstWord_polyTime.comp secondWord_polyTime))
    (pairWith_polyTime _ _
      (shC_polyTime _ (firstWord_polyTime.comp (secondWord_polyTime.comp secondWord_polyTime)))
      (shC_polyTime _ (secondWord_polyTime.comp (secondWord_polyTime.comp secondWord_polyTime))))

theorem shiftLab_rep (nw : Word) (q : Labels) :
    LabelRep (shiftLab (pairWords nw (labOf q))) (mapLabels (sourceShift (value nw)) q) := by
  refine ⟨_,_,_,rfl,?_,?_,?_⟩ <;>
    simp [shC_value,c1,c2,c3,labOf,labW,natBits_value,mapLabels]

/-- The 561 retained upper reference faces. -/
def refB : List Labels :=
  (SectionC.ReferenceOrderData.referenceArray.toList.drop 1).take 561
/-- The 1236 lower reference faces. -/
def refD : List Labels := SectionC.ReferenceOrderData.referenceArray.toList.drop 562

/-- Relabelled fixed faces of the list `ref`, from a unary `N`. -/
def fixedPart (ref : List Labels) : Word → Word :=
  fun u => mapWith shiftLab (pairWords (lenW u) (encodeList (ref.map labOf)))

theorem fixedPart_polyTime (ref : List Labels) : PolyTime (fixedPart ref) := by
  have h : PolyTime (pairWith lenW (constWord (encodeList (ref.map labOf)))) :=
    pairWith_polyTime _ _ lenW_polyTime (constWord_polyTime _)
  exact polyTime_comp (g:=mapWith shiftLab) (mapWith_polyTime _ shiftLab_polyTime) h

theorem fixedPart_spec (ref : List Labels) (u : Word) :
    ∃lws, fixedPart ref u=encodeList lws ∧ ListRel LabelRep lws (ref.map (mapLabels (sourceShift u.length))) := by
  refine ⟨ref.map (fun q => shiftLab (pairWords (lenW u) (labOf q))),?_,?_⟩
  · simp only [fixedPart,mapWith_spec,List.map_map]; rfl
  · have h := lr_map (R:=LabelRep) (fun q => shiftLab (pairWords (lenW u) (labOf q)))
      (mapLabels (sourceShift u.length)) (fun q => by
        have := shiftLab_rep (lenW u) q
        rw [lenW_value] at this
        exact this) ref
    exact h

/-! ## The source labels -/

/-- Previous label of a loop state `pairWords q acc`: `q - 1`. -/
def pOf (s : Word) : Word := decW (firstWord s)
/-- The two records `(q-1, 0, q)`, `(1, q-1, q)` as an encoded list. -/
def recs : Word → Word :=
  pairWith (pairWith pOf (pairWith (constWord []) firstWord))
    (pairWith (pairWith (constWord [true]) (pairWith pOf firstWord)) (constWord []))

/-- One round: append the two records, increment `q`. -/
def lstep : Word → Word := pairWith (fun s => succW (firstWord s)) (catF secondWord recs)

theorem recs_eq (q acc : Word) : recs (pairWords q acc)=
    encodeList [labW (decW q) [] q,labW [true] (decW q) q] := by
  simp [recs,pairWith,pOf,constWord,labW,encodeList]

theorem lstep_eq (q acc : Word) : lstep (pairWords q acc)=
    pairWords (succW q) (acc++encodeList [labW (decW q) [] q,labW [true] (decW q) q]) := by
  rw [lstep,pairWith,catF_spec]
  simp only [firstWord_pair,secondWord_pair,recs_eq]

theorem lstep_polyTime : PolyTime lstep := by
  have hp : PolyTime pOf := polyTime_comp (g:=decW) decW_polyTime firstWord_polyTime
  have hr : PolyTime recs :=
    pairWith_polyTime _ _ (pairWith_polyTime _ _ hp (pairWith_polyTime _ _ (constWord_polyTime _)
      firstWord_polyTime))
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ (constWord_polyTime _)
        (pairWith_polyTime _ _ hp firstWord_polyTime)) (constWord_polyTime _))
  exact pairWith_polyTime _ _ (polyTime_comp (g:=succW) succW_polyTime firstWord_polyTime)
    (catF_polyTime _ _ secondWord_polyTime hr)

theorem recs_length (a : Word) : (recs a).length≤12*(firstWord a).length+30 := by
  have := decW_length (firstWord a)
  simp only [recs,pairWith,pOf,constWord,pairWords_len,List.length_nil,List.length_cons]
  omega

theorem lstep_iter_polyTime : PolyTime (iterateWord lstep) := by
  apply iterateWord_polyTime_of_counter lstep lstep_polyTime 20 30
  · intro a; simp [lstep,pairWith]
  · intro a
    simp only [lstep,pairWith,firstWord_pair]
    have := succW_length (firstWord a)
    omega
  · intro a
    simp only [lstep,pairWith,secondWord_pair,catF_spec,List.length_append]
    have := recs_length a
    omega

theorem labels_succ (p q k : Nat) : SectionD.SourceRows.labels p q (k+1)=
    (p,0,q)::(1,p,q)::SectionD.SourceRows.labels q (q+1) k := rfl
theorem labels_zero (p q : Nat) : SectionD.SourceRows.labels p q 0=[(0,1,p)] := rfl

theorem lstep_loop : ∀(k : Nat) (q acc : Word), ∃(q' : Word) (ws : List Word) (pre : List Labels),
    iter lstep k (pairWords q acc)=pairWords q' (acc++encodeList ws) ∧ ListRel LabelRep ws pre ∧
      SectionD.SourceRows.labels (value q-1) (value q) k=pre++[(0,1,value q'-1)] := by
  intro k
  induction k with
  | zero =>
    intro q acc
    exact ⟨q,[],[],by simp [encodeList],ListRel.nil,by rw [labels_zero]; rfl⟩
  | succ k ih =>
    intro q acc
    obtain ⟨q',ws,pre,h1,h2,h3⟩ := ih (succW q) (acc++encodeList [labW (decW q) [] q,labW [true] (decW q) q])
    refine ⟨q',[labW (decW q) [] q,labW [true] (decW q) q]++ws,
      (value q-1,0,value q)::(1,value q-1,value q)::pre,?_,?_,?_⟩
    · rw [iter_succ,lstep_eq,h1,encodeList_append,List.append_assoc]
    · refine lr_append (ListRel.cons ?_ (ListRel.cons ?_ ListRel.nil)) h2
      · exact ⟨_,_,_,rfl,decW_value q,rfl,rfl⟩
      · exact ⟨_,_,_,rfl,rfl,decW_value q,rfl⟩
    · rw [labels_succ]
      rw [succW_value] at h3
      simp only [Nat.add_sub_cancel] at h3
      rw [h3]
      rfl

/-- The loop output for `labels 285 286 k` (`k = |tail u|`). -/
def loopOut : Word → Word :=
  catF (fun u => secondWord (iterateWith lstep (constWord (pairWords (natBits 286) [])) tailWord u))
    (fun u => encodeList [labW [] [true] (decW (firstWord
      (iterateWith lstep (constWord (pairWords (natBits 286) [])) tailWord u)))])

theorem loopOut_polyTime : PolyTime loopOut := by
  have hi : PolyTime (iterateWith lstep (constWord (pairWords (natBits 286) [])) tailWord) :=
    iterateWith_polyTime _ _ _ lstep_iter_polyTime (constWord_polyTime _) tailWord_polyTime
  have hl : PolyTime (fun u => encodeList [labW [] [true] (decW (firstWord
      (iterateWith lstep (constWord (pairWords (natBits 286) [])) tailWord u)))]) := by
    have h1 : PolyTime (fun u => decW (firstWord
        (iterateWith lstep (constWord (pairWords (natBits 286) [])) tailWord u))) :=
      polyTime_comp (g:=fun v => decW (firstWord v))
        (polyTime_comp (g:=decW) decW_polyTime firstWord_polyTime) hi
    exact pairWith_polyTime _ _ (pairWith_polyTime _ _ (constWord_polyTime _)
      (pairWith_polyTime _ _ (constWord_polyTime _) h1)) (constWord_polyTime _)
  exact catF_polyTime _ _ (polyTime_comp (g:=secondWord) secondWord_polyTime hi) hl

theorem loopOut_spec (u : Word) : ∃lws, loopOut u=encodeList lws ∧
    ListRel LabelRep lws (SectionD.SourceRows.labels 285 286 (u.length-1)) := by
  obtain ⟨q',ws,pre,h1,h2,h3⟩ := lstep_loop (u.length-1) (natBits 286) []
  rw [natBits_value] at h3
  have e : iterateWith lstep (constWord (pairWords (natBits 286) [])) tailWord u=
      pairWords q' ([]++encodeList ws) := by
    simp only [iterateWith,constWord,tailWord,List.length_tail]
    exact h1
  refine ⟨ws++[labW [] [true] (decW q')],?_,?_⟩
  · simp only [loopOut,catF_spec,e,secondWord_pair,firstWord_pair,List.nil_append,encodeList_append]
  · rw [show (286:Nat)-1=285 from rfl] at h3
    rw [h3]
    exact lr_append h2 (ListRel.cons ⟨_,_,_,rfl,rfl,rfl,decW_value q'⟩ ListRel.nil)

/-- First source label. -/
def partA : Word → Word :=
  condWord nonemptyWord (constWord (encodeList [labOf (2,0,285)])) (constWord (encodeList [labOf (0,1,2)]))
/-- Remaining source labels. -/
def partC : Word → Word :=
  condWord nonemptyWord (catF (constWord (encodeList [labOf (1,2,285)])) loopOut) (constWord [])

theorem partA_polyTime : PolyTime partA :=
  condWord_polyTime _ _ _ nonemptyWord_polyTime (constWord_polyTime _) (constWord_polyTime _)
theorem partC_polyTime : PolyTime partC :=
  condWord_polyTime _ _ _ nonemptyWord_polyTime
    (catF_polyTime _ _ (constWord_polyTime _) loopOut_polyTime) (constWord_polyTime _)

theorem sourcePart_spec (u : Word) : ∃wa wc,
    partA u=encodeList wa ∧ partC u=encodeList wc ∧
    ListRel LabelRep wa ((SectionD.SourceRows.labels 2 285 u.length).take 1) ∧
    ListRel LabelRep wc ((SectionD.SourceRows.labels 2 285 u.length).drop 1) := by
  cases u with
  | nil =>
    refine ⟨[labOf (0,1,2)],[],?_,?_,?_,?_⟩
    · simp [partA,condWord_spec,nonemptyWord_spec,constWord]
    · simp [partC,condWord_spec,nonemptyWord_spec,constWord,encodeList]
    · exact ListRel.cons (labOf_rep _) ListRel.nil
    · exact ListRel.nil
  | cons b t =>
    obtain ⟨lws,h1,h2⟩ := loopOut_spec (b::t)
    refine ⟨[labOf (2,0,285)],labOf (1,2,285)::lws,?_,?_,?_,?_⟩
    · simp [partA,condWord_spec,nonemptyWord_spec,constWord]
    · simp only [partC,condWord_spec,nonemptyWord_spec,catF_spec,constWord,h1]
      simp [encodeList,pairWords_append]
    · simp only [List.length_cons,labels_succ]
      exact ListRel.cons (labOf_rep _) ListRel.nil
    · simp only [List.length_cons,labels_succ,List.drop_succ_cons,List.drop_zero]
      simp only [List.length_cons,Nat.add_sub_cancel] at h2
      exact ListRel.cons (labOf_rep _) h2

/-! ## The full label list -/

/-- **The registered labels** `fullLabels N`, from a unary `N = |u|`. -/
def labelsW : Word → Word :=
  catF partA (catF (fixedPart refB) (catF partC (fixedPart refD)))

theorem labelsW_polyTime : PolyTime labelsW := by
  exact catF_polyTime _ _ partA_polyTime (catF_polyTime _ _ (fixedPart_polyTime _)
    (catF_polyTime _ _ partC_polyTime (fixedPart_polyTime _)))

theorem fullLabels_eq (n : Nat) : SectionD.SourceReferenceSplice.fullLabels n=
    (SectionD.SourceRows.labels 2 285 n).take 1++(refB.map (mapLabels (sourceShift n))++
      ((SectionD.SourceRows.labels 2 285 n).drop 1++refD.map (mapLabels (sourceShift n)))) := by
  show SectionD.SourceReferenceSplice.splice
    (SectionC.ReferenceOrderData.referenceArray.toList.map (mapLabels (sourceShift n)))
    (SectionD.SourceRows.labels 2 285 n)=_
  simp only [SectionD.SourceReferenceSplice.splice,refB,refD,List.map_take,List.map_drop,
    List.append_assoc]

/-- **`LabelsSpecUnary`**: on every input word `u`, `labelsW u` encodes `fullLabels |u|`. -/
theorem labelsW_spec : LabelsSpecUnary labelsW := by
  intro u
  obtain ⟨wa,wc,ha,hc,ra,rc⟩ := sourcePart_spec u
  obtain ⟨wb,hb,rb⟩ := fixedPart_spec refB u
  obtain ⟨wd,hd,rd⟩ := fixedPart_spec refD u
  refine ⟨wa++(wb++(wc++wd)),?_,?_⟩
  · simp only [labelsW,catF_spec,ha,hb,hc,hd,encodeList_append]
  · rw [fullLabels_eq]
    exact lr_append ra (lr_append rb (lr_append rc rd))

/-- Adapter for a binary `N`: clamp `N` to unary at the length of its own word. -/
def labelsBW : Word → Word := fun nw => labelsW (unaryClampW (pairWords nw nw))

theorem labelsBW_polyTime : PolyTime labelsBW :=
  polyTime_comp (g:=labelsW) labelsW_polyTime
    (polyTime_comp (g:=unaryClampW) unaryClampW_polyTime (pairWith_polyTime _ _ polyTime_id polyTime_id))

theorem labelsBW_spec : LabelsSpecBounded labelsBW := by
  intro nw h
  obtain ⟨lws,e,r⟩ := labelsW_spec (unaryClampW (pairWords nw nw))
  refine ⟨lws,e,?_⟩
  rw [unaryClampW_spec,List.length_replicate,Nat.min_eq_left h] at r
  exact r

end ConvexUnfolding.SectionI.Reg3
