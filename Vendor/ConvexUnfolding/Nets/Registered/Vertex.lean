module

public import ConvexUnfolding.Nets.Registered.Sort
public import ConvexUnfolding.Nets.Registered.CoreAssembly2
public import ConvexUnfolding.Machines.Verifier.EdgeLabelSort

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Registered `Con.vertexE3` lookup on circuit-body words

Module `ConvexUnfolding.Nets.Registered.Vertex`, namespace `ConvexUnfolding.SectionI.Reg2`.

Proved (every `PolyTime` is the unchanged `Complexity.PolyTime`, on every input word):

* `rangeW`: `rangeW u = encodeList ((List.range u.length).map cnt)` with `value (cnt j) = j`
  (`rangeW_spec`, `rangeW_polyTime`, unconditional);
* `scanG`: on `pairWords (pairWords (encodeList lws) (encodeList fws)) vw` it returns the corner
  word of the first facet word whose label triple contains `value vw` (zip semantics, exactly
  `List.findSome?` of `Con.cornerOf`): `scan_pointRep`;
* `vertWOf labelsW` with `vertWOf_polyTime` (given `PolyTime labelsW`) and `vertWOf_spec`: the
  variant `VertexWSpec'` of the design notes §1 — the binding
  `VertexWSpec` plus the side condition `value nw ≤ nw.length + 901`, given REG3's
  `LabelsSpecU labelsW`. (`VertexWSpec` itself cannot hold for a `PolyTime` program, see
  the design notes §1.)

Nothing geometric is claimed; `vertexExpr o v = some e` for actual outputs is CON's lemma.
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
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionG.EdgeWordTools (guardWord guardWord_polyTime guardWord_length guardWord_eq)
open ConvexUnfolding.SectionG.EdgeLabelSort (eqLab eqLab_pair eqLab_polyTime)
open ConvexUnfolding.SectionI.Reg (ListRel revListW revListW_spec revListW_polyTime mapWith mapWith_spec
  mapWith_polyTime succW succW_value succW_polyTime succW_eq shiftW shiftW_spec shiftW_polyTime
  unaryClampW unaryClampW_spec unaryClampW_polyTime LabelRep LabelsSpecU PointRep FacetRep CircuitsRep)

/-! ## Binary counters `0 … m-1` -/

/-- The `j`-th counter word (`j` successor steps from `[]`). -/
def cnt (j : Nat) : W := iter succW j []

theorem cnt_value (j : Nat) : value (cnt j)=j := by
  simp [cnt,iter_succW_value,value]

theorem cnt_succ (j : Nat) : cnt (j+1)=succW (cnt j) := iter_succ_outer _ _ _

theorem cnt_length (j : Nat) : (cnt j).length≤j := by
  cases j with
  | zero => simp [cnt]
  | succ j =>
    rw [cnt_succ,succW_eq]
    apply trim_length_of_value_lt
    rw [add_value,cnt_value]
    have h1 : value [true]=1 := rfl
    rw [h1]
    exact Nat.lt_two_pow_self

def rStep : W → W := fun w =>
  pairWords (succW (firstWord (firstWord w))) (pairWords (firstWord (firstWord w)) (secondWord (firstWord w)))
/-- Guard bound: length `|acc| + 4|x| + 3` on `pairWords acc x`. -/
def rB : W → W := fun w => pairWords (secondWord w) (pairWords (secondWord w) (pairWords [] (firstWord w)))
def rStepG : W → W := guardWord rStep rB firstWord

def rState (j : Nat) : W := pairWords (cnt j) (encodeList ((List.range j).map cnt).reverse)

theorem rStepG_eq (j : Nat) (u : W) (hj : j+1≤u.length) : rStepG (pairWords (rState j) u)=rState (j+1) := by
  have e : rStep (pairWords (rState j) u)=rState (j+1) := by
    simp only [rStep,rState,firstWord_pair,secondWord_pair,List.range_succ,List.map_append,List.map_cons,
      List.map_nil,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,cnt_succ]
    rfl
  rw [rStepG,guardWord_eq _ _ _ _ ?_,e]
  rw [e]
  have h1 := cnt_length (j+1)
  simp only [rState,rB,firstWord_pair,secondWord_pair,Complexity.pairWords_length,List.range_succ,
    List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.length_nil] at h1 ⊢
  simp only [List.singleton_append,encodeList,Complexity.pairWords_length]
  omega

theorem rFold (u : W) : ∀k j, j+k≤u.length →
    (List.replicate k u).foldl (fun a x => rStepG (pairWords a x)) (rState j)=rState (j+k) := by
  intro k
  induction k with
  | zero => intro j _; rfl
  | succ k ih =>
    intro j hj
    rw [List.replicate_succ,List.foldl_cons,rStepG_eq j u (by omega),ih (j+1) (by omega)]
    congr 1
    omega

theorem encodeList_replicate_nil (m : Nat) : encodeList (List.replicate m [])=List.replicate m false := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ,encodeList,ih,pairWords]

/-- `rangeW u = encodeList [cnt 0, …, cnt (|u|-1)]`. -/
def rangeW (u : W) : W :=
  revListW (secondWord (foldWord rStepG (pairWords (pairWords [] [])
    (mapWith firstWord (pairWords u (shiftW (fun _ => false) u))))))

theorem rangeW_spec (u : W) : rangeW u=encodeList ((List.range u.length).map cnt) := by
  have e1 : shiftW (fun _ => false) u=encodeList (List.replicate u.length []) := by
    rw [shiftW_spec,encodeList_replicate_nil,List.map_const',List.reverse_replicate]
  have e2 : pairWords ([] : W) []=rState 0 := rfl
  rw [rangeW,e1,mapWith_spec,List.map_replicate,firstWord_pair,e2,foldWord_spec,rFold u u.length 0 (by omega),
    Nat.zero_add,rState,secondWord_pair,revListW_spec,List.reverse_reverse]

theorem rangeW_polyTime : PolyTime rangeW := by
  have hstep : PolyTime rStep :=
    pairWith_polyTime _ _ (polyTime_comp (g:=succW) succW_polyTime
      (polyTime_comp (g:=firstWord) firstWord_polyTime firstWord_polyTime))
      (pairWith_polyTime _ _ (polyTime_comp (g:=firstWord) firstWord_polyTime firstWord_polyTime)
        (polyTime_comp (g:=secondWord) secondWord_polyTime firstWord_polyTime))
  have hB : PolyTime rB :=
    pairWith_polyTime _ _ secondWord_polyTime (pairWith_polyTime _ _ secondWord_polyTime
      (pair_const_polyTime [] _ firstWord_polyTime))
  have hG : PolyTime rStepG := guardWord_polyTime _ _ _ hstep hB firstWord_polyTime
  have hf := foldWord_polyTime rStepG hG 4 3 (fun acc x => by
    show (guardWord rStep rB firstWord (pairWords acc x)).length≤_
    have := guardWord_length rStep rB firstWord (pairWords acc x)
    simp only [rB,firstWord_pair,secondWord_pair,Complexity.pairWords_length,List.length_nil] at this
    omega)
  have hm : PolyTime (fun u => mapWith firstWord (pairWords u (shiftW (fun _ => false) u))) :=
    polyTime_comp (g:=mapWith firstWord) (mapWith_polyTime _ firstWord_polyTime)
      (pairWith_polyTime _ _ polyTime_id (shiftW_polyTime _))
  exact polyTime_comp (g:=revListW) revListW_polyTime (polyTime_comp (g:=secondWord) secondWord_polyTime
    (polyTime_comp (g:=foldWord rStepG) hf (pair_const_polyTime (pairWords [] []) _ hm)))

/-! ## First-occurrence scan over `zip labels facets` -/

/-- Scan state: label value word, remaining facet words, pending flag, result. -/
def sc (vw r : W) (p : Bool) (res : W) : W := pairWords (pairWords vw r) (pairWords [p] res)

def sV : W → W := fun w => firstWord (firstWord (firstWord w))
def sR : W → W := fun w => secondWord (firstWord (firstWord w))
def sP : W → W := fun w => headWord (firstWord (secondWord (firstWord w)))
def sF : W → W := fun w => firstWord (sR w)
def m1 : W → W := fun w => eqLab (pairWords (firstWord (secondWord w)) (sV w))
def m2 : W → W := fun w => eqLab (pairWords (firstWord (secondWord (secondWord w))) (sV w))
def m3 : W → W := fun w => eqLab (pairWords (secondWord (secondWord (secondWord w))) (sV w))
def foundW : W → W :=
  combine (· && ·) sP (combine (· && ·) (fun w => nonemptyWord (sR w)) (combine (· || ·) m1 (combine (· || ·) m2 m3)))
def cornerW : W → W :=
  condWord m1 (fun w => firstWord (sF w)) (condWord m2 (fun w => firstWord (secondWord (sF w)))
    (fun w => firstWord (secondWord (secondWord (sF w)))))
def advW : W → W := fun w => pairWords (sV w) (secondWord (sR w))
def scStep : W → W :=
  condWord foundW (pairWith advW (fun w => pairWords [false] (cornerW w))) (pairWith advW (fun w => secondWord (firstWord w)))
def scStepG : W → W := guardWord scStep gB firstWord

theorem scStepG_polyTime : PolyTime scStepG := by
  have f1 := firstWord_polyTime
  have s1 := secondWord_polyTime
  have hV : PolyTime sV := polyTime_comp (g:=firstWord) f1 (polyTime_comp (g:=firstWord) f1 f1)
  have hR : PolyTime sR := polyTime_comp (g:=secondWord) s1 (polyTime_comp (g:=firstWord) f1 f1)
  have hP : PolyTime sP := polyTime_comp (g:=headWord) headWord_polyTime
    (polyTime_comp (g:=firstWord) f1 (polyTime_comp (g:=secondWord) s1 f1))
  have hF : PolyTime sF := polyTime_comp (g:=firstWord) f1 hR
  have s2 : PolyTime (fun w => secondWord (secondWord w)) := polyTime_comp (g:=secondWord) s1 s1
  have hm1 : PolyTime m1 := polyTime_comp (g:=eqLab) eqLab_polyTime
    (pairWith_polyTime _ _ (polyTime_comp (g:=firstWord) f1 s1) hV)
  have hm2 : PolyTime m2 := polyTime_comp (g:=eqLab) eqLab_polyTime
    (pairWith_polyTime _ _ (polyTime_comp (g:=firstWord) f1 s2) hV)
  have hm3 : PolyTime m3 := polyTime_comp (g:=eqLab) eqLab_polyTime
    (pairWith_polyTime _ _ (polyTime_comp (g:=secondWord) s1 s2) hV)
  have hfound : PolyTime foundW :=
    combine_polyTime _ _ _ hP (combine_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime hR)
      (combine_polyTime _ _ _ hm1 (combine_polyTime _ _ _ hm2 hm3)))
  have hcorner : PolyTime cornerW :=
    condWord_polyTime _ _ _ hm1 (polyTime_comp (g:=firstWord) f1 hF)
      (condWord_polyTime _ _ _ hm2 (polyTime_comp (g:=firstWord) f1 (polyTime_comp (g:=secondWord) s1 hF))
        (polyTime_comp (g:=firstWord) f1 (polyTime_comp (g:=secondWord) s1 (polyTime_comp (g:=secondWord) s1 hF))))
  have hadv : PolyTime advW := pairWith_polyTime _ _ hV (polyTime_comp (g:=secondWord) s1 hR)
  exact guardWord_polyTime _ _ _ (condWord_polyTime _ _ _ hfound
    (pairWith_polyTime _ _ hadv (pair_const_polyTime [false] _ hcorner))
    (pairWith_polyTime _ _ hadv (polyTime_comp (g:=secondWord) s1 f1))) gB_polyTime f1

theorem sc_length (vw r : W) (p : Bool) (res : W) :
    (sc vw r p res).length=4*vw.length+2*r.length+6+res.length := by
  simp only [sc,Complexity.pairWords_length,List.length_cons,List.length_nil]
  omega

theorem scStepG_false (vw r res lw : W) : scStepG (pairWords (sc vw r false res) lw)=sc vw (secondWord r) false res := by
  have e : scStep (pairWords (sc vw r false res) lw)=sc vw (secondWord r) false res := by
    simp [scStep,foundW,combine_spec,sP,headWord_spec,condWord_spec,sc,pairWith,advW,sV,sR]
  rw [scStepG,guardWord_eq _ _ _ _ ?_,e]
  rw [e]
  have := projections_length r
  simp only [gB,firstWord_pair,secondWord_pair,Complexity.pairWords_length,sc_length,List.length_nil]
  omega

theorem scStepG_true (vw fw rest a b c : W) :
    scStepG (pairWords (sc vw (pairWords fw rest) true []) (pairWords a (pairWords b c)))=
      if value a=value vw then sc vw rest false (firstWord fw)
      else if value b=value vw then sc vw rest false (firstWord (secondWord fw))
      else if value c=value vw then sc vw rest false (firstWord (secondWord (secondWord fw)))
      else sc vw rest true [] := by
  have e : scStep (pairWords (sc vw (pairWords fw rest) true []) (pairWords a (pairWords b c)))=
      if value a=value vw then sc vw rest false (firstWord fw)
      else if value b=value vw then sc vw rest false (firstWord (secondWord fw))
      else if value c=value vw then sc vw rest false (firstWord (secondWord (secondWord fw)))
      else sc vw rest true [] := by
    by_cases h1 : value a=value vw <;> by_cases h2 : value b=value vw <;> by_cases h3 : value c=value vw <;>
      simp [scStep,foundW,cornerW,combine_spec,sP,headWord_spec,condWord_spec,sc,pairWith,advW,sV,sR,sF,
        m1,m2,m3,eqLab_pair,nonemptyWord_spec,pairWords_ne_nil,h1,h2,h3]
  rw [scStepG,guardWord_eq _ _ _ _ ?_,e]
  rw [e]
  have p1 := projections_length fw
  have p2 := projections_length (secondWord fw)
  have p3 := projections_length (secondWord (secondWord fw))
  simp only [gB,firstWord_pair,secondWord_pair,Complexity.pairWords_length,sc_length,List.length_nil]
  split
  · simp only [sc_length]; omega
  · split
    · simp only [sc_length]; omega
    · split
      · simp only [sc_length]; omega
      · simp only [sc_length,List.length_nil]; omega

theorem scFold_done (vw : W) : ∀(lws : List W) (r res : W),
    secondWord (secondWord (lws.foldl (fun a x => scStepG (pairWords a x)) (sc vw r false res)))=res := by
  intro lws
  induction lws with
  | nil => intro r res; simp [sc]
  | cons lw lws ih => intro r res; rw [List.foldl_cons,scStepG_false,ih]

theorem cornerOf_eq (v : Nat) (q : SectionC.HistoryPlan.Labels) (f : SectionC.LiteralStellarBirth.EFacet) :
    Con.cornerOf v q f=if q.1=v then some f.p0 else if q.2.1=v then some f.p1 else if q.2.2=v then some f.p2
      else none := rfl

/-- **Meaning of the scan**: the first corner with label `value vw` along `zip labels facets`. -/
theorem scan_pointRep (nodes : List SectionC.CircuitProgram.Node) (vw : W) :
    ∀{lws : List W} {qs : List SectionC.HistoryPlan.Labels}, ListRel LabelRep lws qs →
    ∀{fws : List W} {fs : List SectionC.LiteralStellarBirth.EFacet}, ListRel (FacetRep nodes) fws fs →
    ∀e, (qs.zip fs).findSome? (fun p => Con.cornerOf (value vw) p.1 p.2)=some e →
      PointRep nodes (secondWord (secondWord (lws.foldl (fun a x => scStepG (pairWords a x))
        (sc vw (encodeList fws) true [])))) e := by
  intro lws qs hq
  induction hq with
  | nil => intro fws fs _ e he; simp at he
  | cons hlq _ ih =>
    intro fws fs hf e he
    cases hf with
    | nil => simp at he
    | cons hff hfrest =>
      obtain ⟨a,b,c,rfl,ha,hb,hc⟩ := hlq
      obtain ⟨w0,w1,w2,wn,rfl,h0,h1,h2,_⟩ := hff
      rw [List.zip_cons_cons,List.findSome?_cons,cornerOf_eq] at he
      rw [List.foldl_cons]
      simp only [encodeList]
      rw [← ha,← hb,← hc] at he
      rw [scStepG_true]
      by_cases e1 : value a=value vw
      · simp only [e1,↓reduceIte,Option.some.injEq] at he ⊢
        subst he
        rw [scFold_done]
        simpa using h0
      · simp only [e1,↓reduceIte] at he ⊢
        by_cases e2 : value b=value vw
        · simp only [e2,↓reduceIte,Option.some.injEq] at he ⊢
          subst he
          rw [scFold_done]
          simpa using h1
        · simp only [e2,↓reduceIte] at he ⊢
          by_cases e3 : value c=value vw
          · simp only [e3,↓reduceIte,Option.some.injEq] at he ⊢
            subst he
            rw [scFold_done]
            simpa using h2
          · simp only [e3,↓reduceIte] at he ⊢
            exact ih hfrest e he

/-- Per-vertex scan on `pairWords (pairWords labelsList facetsList) vw`. -/
def scanG : W → W := fun w =>
  secondWord (secondWord (foldWord scStepG (pairWords
    (pairWords (pairWords (secondWord w) (secondWord (firstWord w))) (pairWords [true] []))
    (firstWord (firstWord w)))))

theorem scanG_polyTime : PolyTime scanG := by
  have hf := foldWord_polyTime scStepG scStepG_polyTime 2 2 (fun acc x => by
    show (guardWord scStep gB firstWord (pairWords acc x)).length≤_
    have := guardWord_length scStep gB firstWord (pairWords acc x)
    simp only [gB,firstWord_pair,secondWord_pair,Complexity.pairWords_length,List.length_nil] at this
    omega)
  have hinit : PolyTime (fun w => pairWords
      (pairWords (pairWords (secondWord w) (secondWord (firstWord w))) (pairWords [true] []))
      (firstWord (firstWord w))) :=
    pairWith_polyTime _ _ (pairWith_polyTime _ _ (pairWith_polyTime _ _ secondWord_polyTime
      (polyTime_comp (g:=secondWord) secondWord_polyTime firstWord_polyTime)) (constWord_polyTime _))
      (polyTime_comp (g:=firstWord) firstWord_polyTime firstWord_polyTime)
  exact polyTime_comp (g:=secondWord) secondWord_polyTime (polyTime_comp (g:=secondWord) secondWord_polyTime
    (polyTime_comp (g:=foldWord scStepG) hf hinit))

/-! ## Assembly -/

/-- A word of length `|nw| + 901`. -/
def vB : W → W := fun nw => appendWord (pairWith (shiftW (fun _ => true)) (constWord (List.replicate 901 true)) nw)
/-- Unary `min (value nw) (|nw|+901)` from `pairWords nw w`. -/
def nUW : W → W := fun a => unaryClampW (pairWords (firstWord a) (vB (firstWord a)))
/-- Unary `N + 901`. -/
def mW : W → W := fun a => appendWord (pairWith nUW (constWord (List.replicate 901 true)) a)

/-- **Registered vertex lookup**, parametric in REG3's registered `fullLabels` on unary `N`. -/
def vertWOf (labelsW : W → W) : W → W := fun a =>
  mapWith scanG (pairWords (pairWords (labelsW (nUW a)) (secondWord (secondWord a))) (rangeW (mW a)))

theorem vB_length (nw : W) : (vB nw).length=nw.length+901 := by
  simp only [vB,pairWith,appendWord_pair,shiftW_spec,constWord,List.length_append,List.length_reverse,
    List.length_map,List.length_replicate]

theorem vertWOf_polyTime (labelsW : W → W) (hL : PolyTime labelsW) : PolyTime (vertWOf labelsW) := by
  have hvB : PolyTime vB := polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime _ _ (shiftW_polyTime _) (constWord_polyTime _))
  have hn : PolyTime nUW := polyTime_comp (g:=unaryClampW) unaryClampW_polyTime
    (pairWith_polyTime _ _ firstWord_polyTime (polyTime_comp (g:=vB) hvB firstWord_polyTime))
  have hm : PolyTime mW := polyTime_comp (g:=appendWord) appendWord_polyTime
    (pairWith_polyTime _ _ hn (constWord_polyTime _))
  exact polyTime_comp (g:=mapWith scanG) (mapWith_polyTime _ scanG_polyTime)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ (polyTime_comp (g:=labelsW) hL hn)
      (polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime))
      (polyTime_comp (g:=rangeW) rangeW_polyTime hm))

theorem vertexExpr_eq (o : SectionD.BinarySourceAssembly.Output) (v : Nat) :
    Con.vertexExpr o v=((SectionD.SourceReferenceSplice.fullLabels (Con.nOf o)).zip o.facets).findSome?
      (fun p => Con.cornerOf v p.1 p.2) := rfl

theorem vertexCount_eq (o : SectionD.BinarySourceAssembly.Output) : Con.vertexCount o=901+Con.nOf o := rfl

/-- **`VertexWSpec'`**: `VertexWSpec` with `value nw ≤ |nw| + 901`,
for any `labelsW` satisfying REG3's `LabelsSpecU`. -/
theorem vertWOf_spec (labelsW : W → W) (hL : LabelsSpecU labelsW) :
    ∀(o : SectionD.BinarySourceAssembly.Output) (nw w : W) nodes, value nw=Con.nOf o →
      value nw≤nw.length+901 → CircuitsRep w nodes o.facets →
        ∃pws : List W, vertWOf labelsW (pairWords nw w)=encodeList pws ∧ pws.length=Con.vertexCount o ∧
          ∀v (hv : v<pws.length) e, Con.vertexExpr o v=some e → PointRep nodes (pws[v]'hv) e := by
  intro o nw w nodes hn hb hc
  obtain ⟨p,pw,fws,rfl,_,_,hf⟩ := hc
  have hU : nUW (pairWords nw (pairWords pw (encodeList fws)))=List.replicate (Con.nOf o) true := by
    simp only [nUW,firstWord_pair,unaryClampW_spec,vB_length]
    rw [← hn]; congr 1; omega
  obtain ⟨lws,hl,hrel⟩ := hL (Con.nOf o)
  have hm : (mW (pairWords nw (pairWords pw (encodeList fws)))).length=Con.nOf o+901 := by
    simp only [mW,pairWith,appendWord_pair,hU,constWord,List.length_append,List.length_replicate]
  refine ⟨((List.range (Con.nOf o+901)).map cnt).map
      (fun x => scanG (pairWords (pairWords (encodeList lws) (encodeList fws)) x)),?_,?_,?_⟩
  · simp only [vertWOf,hU,hl,secondWord_pair]
    rw [rangeW_spec,hm,mapWith_spec]
  · simp [vertexCount_eq]; omega
  · intro v hv e he
    simp only [List.getElem_map,List.getElem_range]
    simp only [scanG,firstWord_pair,secondWord_pair]
    have e0 : pairWords (pairWords (cnt v) (encodeList fws)) (pairWords [true] [])=sc (cnt v) (encodeList fws) true [] := rfl
    rw [e0,foldWord_spec]
    rw [vertexExpr_eq,← cnt_value v] at he
    exact scan_pointRep nodes (cnt v) hrel hf e he

end ConvexUnfolding.SectionI.Reg2
