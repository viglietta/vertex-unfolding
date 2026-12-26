module

public import ConvexUnfolding.Nets.Registered.WeightsAssembly

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered truth weights, from a registered padded compiled CNF

Module `ConvexUnfolding.Nets.Registered.TruthRows`.

`SATWeights.truthWeight (range V) F i pol = value8 (F.map (occurrences i pol)) + 8^M·8^i`
(`M = |F|`, `i < V`). Given the compiled CNF `F = paddedCompile n f` as data (`CnfSpec`: an
encoded list of clause words, each an encoded list of literal words `pairWords [positive] var`,
`var` binary), `truthWOf cnfW` computes all `2V` truth weights:

* the unary index list `[1^0, …, 1^(V-1)]` by a counter loop (`idxW`);
* for every index `i` and polarity, the base-8 digit row: for every clause a registered fold
  counts the literals equal to `(i, pol)` (`cntStep`), the count (`≤ 3` because `F` is a
  3-CNF, `CountingCNF.compile_three`) becomes a 3-bit digit (`digitOf`); the digits are
  concatenated (`Reg.catMapW`) and followed by `0^(3i) 1`, the bits of `8^(M+i)`;
* the rows are produced by nested `Reg.mapWith` and flattened.

Proved (all `PolyTime` on every input word):
* `truthWOf_polyTime : PolyTime cnfW → PolyTime (truthWOf cnfW)`;
* **`truthWOf_spec : CnfSpec cnfW → TruthSpec (truthWOf cnfW)`**;
* hence `weightsW_of_cnf`: `CnfSpec cnfW → PolyTime cnfW →
  Reg.WeightsSpec (weightsWOf (truthWOf cnfW)) ∧ PolyTime (weightsWOf (truthWOf cnfW))`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg3

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList foldWord foldWord_spec foldWord_polyTime)
open ConvexUnfolding.SectionF.SignedRationalField (lessOf lessOf_spec lessOf_polyTime)
open ConvexUnfolding.SectionI.Reg (ListRel natBits natBits_value lenW lenW_value lenW_polyTime
  mapWith mapWith_spec mapWith_polyTime catMapW catMapW_spec catMapW_polyTime)

/-! ## Compiled CNF as data -/

/-- A literal word `pairWords [positive] var` (binary variable index). -/
def LitRep (lw : Word) (l : Complexity.SAT.Literal) : Prop :=
  ∃vw, lw=pairWords [l.positive] vw ∧ value vw=l.var

/-- A clause word: the encoded list of its literal words. -/
def ClauseRep (cw : Word) (c : Complexity.SAT.Clause) : Prop :=
  ∃lws, cw=encodeList lws ∧ ListRel LitRep lws c

/-- The padded compiled CNF of a valid source word as data (remaining obligation). -/
def CnfSpec (cnfW : Word → Word) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∃cws, cnfW x=encodeList cws ∧
    ListRel ClauseRep cws (CountingCNF.paddedCompile src.variables src.clauses)

/-! ## Occurrence counts -/

/-- Match test on `pairWords (pairWords iu polw) lw`: `value var = |iu|` and the polarity bit
equals the head of `polw`. -/
def matchW : Word → Word :=
  combine (· && ·)
    (combine (fun a b => !a && !b)
      (lessOf (fun a => secondWord (secondWord a)) (fun a => lenW (firstWord (firstWord a))))
      (lessOf (fun a => lenW (firstWord (firstWord a))) (fun a => secondWord (secondWord a))))
    (combine (fun a b => a==b) (fun a => firstWord (secondWord a)) (fun a => secondWord (firstWord a)))

theorem matchW_polyTime : PolyTime matchW := by
  have hv : PolyTime (fun a => secondWord (secondWord a)) := secondWord_polyTime.comp secondWord_polyTime
  have hi : PolyTime (fun a => lenW (firstWord (firstWord a))) :=
    polyTime_comp (g:=lenW) lenW_polyTime (firstWord_polyTime.comp firstWord_polyTime)
  exact combine_polyTime _ _ _
    (combine_polyTime _ _ _ (lessOf_polyTime _ _ hv hi) (lessOf_polyTime _ _ hi hv))
    (combine_polyTime _ _ _ (firstWord_polyTime.comp secondWord_polyTime)
      (secondWord_polyTime.comp firstWord_polyTime))

theorem matchW_lit (iu : Word) (pol : Bool) (lw : Word) (l : Complexity.SAT.Literal) (h : LitRep lw l) :
    (matchW (pairWords (pairWords iu [pol]) lw)).headD false=
      decide (l.var=iu.length ∧ l.positive=pol) := by
  obtain ⟨vw,rfl,hv⟩ := h
  simp only [matchW,combine_spec,lessOf_spec,firstWord_pair,secondWord_pair,lenW_value,hv,
    List.headD_cons]
  by_cases h1 : l.var=iu.length
  · rw [h1]; cases hp : l.positive <;> cases pol <;> simp
  · have : l.var<iu.length ∨ iu.length<l.var := by omega
    rcases this with h2|h2
    · have h3 : ¬iu.length<l.var := by omega
      simp [h1,h2,h3]
    · have h3 : ¬l.var<iu.length := by omega
      simp [h1,h2,h3]

/-- Fold step on `pairWords (pairWords ctx cnt) lw`: append `true` to `cnt` on a match. -/
def cntStep : Word → Word :=
  pairWith (fun a => firstWord (firstWord a))
    (catF (fun a => secondWord (firstWord a))
      (condWord (fun a => matchW (pairWords (firstWord (firstWord a)) (secondWord a)))
        (constWord [true]) (constWord [])))

theorem cntStep_polyTime : PolyTime cntStep :=
  pairWith_polyTime _ _ (firstWord_polyTime.comp firstWord_polyTime)
    (catF_polyTime _ _ (secondWord_polyTime.comp firstWord_polyTime)
      (condWord_polyTime _ _ _
        (polyTime_comp (g:=matchW) matchW_polyTime (pairWith_polyTime _ _
          (firstWord_polyTime.comp firstWord_polyTime) secondWord_polyTime))
        (constWord_polyTime _) (constWord_polyTime _)))

theorem cntStep_growth (acc x : Word) : (cntStep (pairWords acc x)).length≤acc.length+0*x.length+2 := by
  have h := pairShape' acc
  simp only [cntStep,pairWith,firstWord_pair,secondWord_pair,catF_spec,condWord_spec,constWord,
    pairWords_len,List.length_append]
  split <;> simp <;> omega

theorem cnt_fold (iu : Word) (pol : Bool) : ∀(lws : List Word) (c : Complexity.SAT.Clause), ListRel LitRep lws c →
    ∀cnt : Word, lws.foldl (fun a x => cntStep (pairWords a x)) (pairWords (pairWords iu [pol]) cnt)=
      pairWords (pairWords iu [pol]) (cnt++List.replicate (SATEncoding.occurrences iu.length pol c) true) := by
  intro lws c h
  induction h with
  | nil => intro cnt; simp [SATEncoding.occurrences,FiniteSum.total]
  | @cons lw l lws c hl _ ih =>
    intro cnt
    rw [List.foldl_cons]
    have e : cntStep (pairWords (pairWords (pairWords iu [pol]) cnt) lw)=
        pairWords (pairWords iu [pol])
          (cnt++if l.var=iu.length ∧ l.positive=pol then [true] else []) := by
      have hm := matchW_lit iu pol lw l hl
      simp only [cntStep,pairWith,firstWord_pair,secondWord_pair,catF_spec,condWord_spec,hm,constWord]
      by_cases hc : l.var=iu.length ∧ l.positive=pol <;> simp [hc]
    rw [e,ih]
    congr 1
    simp only [SATEncoding.occurrences,FiniteSum.total,SATEncoding.literalEntry]
    by_cases hc : l.var=iu.length ∧ l.positive=pol
    · simp only [hc,and_self,ite_true]
      rw [Nat.add_comm,List.append_assoc]; rfl
    · simp [hc]

/-- 3-bit digit `min |u| 3`. -/
def digitOf : Word → Word :=
  condWord (lessOf lenW (constWord (natBits 1))) (constWord [false,false,false])
    (condWord (lessOf lenW (constWord (natBits 2))) (constWord [true,false,false])
      (condWord (lessOf lenW (constWord (natBits 3))) (constWord [false,true,false])
        (constWord [true,true,false])))

theorem digitOf_polyTime : PolyTime digitOf := by
  have t := fun k => lessOf_polyTime _ _ lenW_polyTime (constWord_polyTime (natBits k))
  exact condWord_polyTime _ _ _ (t 1) (constWord_polyTime _)
    (condWord_polyTime _ _ _ (t 2) (constWord_polyTime _)
      (condWord_polyTime _ _ _ (t 3) (constWord_polyTime _) (constWord_polyTime _)))

theorem digitOf_spec (u : Word) (h : u.length≤3) :
    (digitOf u).length=3 ∧ value (digitOf u)=u.length := by
  simp only [digitOf,condWord_spec,lessOf_spec,lenW_value,constWord,natBits_value,List.headD_cons]
  have : u.length=0 ∨ u.length=1 ∨ u.length=2 ∨ u.length=3 := by omega
  rcases this with e|e|e|e <;> simp [e,value,bit]

/-- The digit of one clause; input `pairWords (pairWords iu polw) clauseWord`. -/
def digW : Word → Word :=
  fun a => digitOf (secondWord (foldWord cntStep (pairWords (pairWords (firstWord a) []) (secondWord a))))

theorem digW_polyTime : PolyTime digW := by
  have hf := foldWord_polyTime cntStep cntStep_polyTime 0 2 cntStep_growth
  exact polyTime_comp (g:=fun v => digitOf (secondWord v))
    (polyTime_comp (g:=digitOf) digitOf_polyTime secondWord_polyTime)
    (polyTime_comp (g:=foldWord cntStep) hf
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime _))
        secondWord_polyTime))

theorem occurrences_le (i : Nat) (pol : Bool) (c : Complexity.SAT.Clause) :
    SATEncoding.occurrences i pol c≤c.length := by
  induction c with
  | nil => simp [SATEncoding.occurrences,FiniteSum.total]
  | cons l c ih =>
    simp only [SATEncoding.occurrences,FiniteSum.total,SATEncoding.literalEntry] at ih ⊢
    split <;> simp <;> omega

theorem digW_spec (iu : Word) (pol : Bool) (cw : Word) (c : Complexity.SAT.Clause) (h : ClauseRep cw c)
    (h3 : c.length≤3) : (digW (pairWords (pairWords iu [pol]) cw)).length=3 ∧
      value (digW (pairWords (pairWords iu [pol]) cw))=SATEncoding.occurrences iu.length pol c := by
  obtain ⟨lws,rfl,hl⟩ := h
  have e := cnt_fold iu pol lws c hl []
  have hle := occurrences_le iu.length pol c
  simp only [digW,firstWord_pair,secondWord_pair,foldWord_spec,e,List.nil_append]
  have := digitOf_spec (List.replicate (SATEncoding.occurrences iu.length pol c) true) (by simp; omega)
  simpa using this

/-! ## Rows -/

/-- Truth weight row; input `pairWords (pairWords iu polw) cnfWord`. -/
def rowW : Word → Word :=
  catF (fun a => catMapW (fun w => w) (mapWith digW a))
    (catF (fun a => blockOf [false,false,false] (fun a => firstWord (firstWord a)) a) (constWord [true]))

theorem rowW_polyTime : PolyTime rowW :=
  catF_polyTime _ _
    (polyTime_comp (g:=catMapW (fun w => w)) (catMapW_polyTime _ polyTime_id 1 0 (fun x => by omega))
      (mapWith_polyTime _ digW_polyTime))
    (catF_polyTime _ _ (blockOf_polyTime _ _ (firstWord_polyTime.comp firstWord_polyTime))
      (constWord_polyTime _))

theorem digits_value (iu : Word) (pol : Bool) : ∀(cws : List Word) (F : Complexity.SAT.CNF),
    ListRel ClauseRep cws F → Complexity.SAT.IsThreeCNF F →
      ((cws.map (fun cw => digW (pairWords (pairWords iu [pol]) cw))).flatMap (fun w => w)).length=3*F.length ∧
      value ((cws.map (fun cw => digW (pairWords (pairWords iu [pol]) cw))).flatMap (fun w => w))=
        Radix.value 8 (F.map (SATEncoding.occurrences iu.length pol)) := by
  intro cws F h
  induction h with
  | nil => intro _; simp [Radix.value,value]
  | @cons cw c cws F hc _ ih =>
    intro h3
    have ht : Complexity.SAT.IsThreeCNF F := fun d hd => h3 d (by simp [hd])
    obtain ⟨l1,v1⟩ := digW_spec iu pol cw c hc (h3 c (by simp))
    obtain ⟨l2,v2⟩ := ih ht
    simp only [List.map_cons,List.flatMap_cons,List.length_append,l1,l2,value_append,v1,v2,
      Radix.value,List.length_cons]
    constructor
    · omega
    · first | trivial | rfl

theorem value_zeros3 (n : Nat) : value ((List.replicate n [false,false,false]).flatten)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,value,bit,ih]

theorem rowW_spec (iu : Word) (pol : Bool) (cws : List Word) (F : Complexity.SAT.CNF)
    (h : ListRel ClauseRep cws F) (h3 : Complexity.SAT.IsThreeCNF F) :
    value (rowW (pairWords (pairWords iu [pol]) (encodeList cws)))=
      Radix.value 8 (F.map (SATEncoding.occurrences iu.length pol))+8^F.length*8^iu.length := by
  obtain ⟨l2,v2⟩ := digits_value iu pol cws F h h3
  simp only [rowW,catF_spec,mapWith_spec,catMapW_spec,blockOf_spec,firstWord_pair,constWord]
  rw [value_append,value_append,l2,v2,flatten_replicate_length,value_zeros3]
  simp only [List.length_cons,List.length_nil]
  rw [show (8:Nat)=2^3 from rfl,← Nat.pow_mul,← Nat.pow_mul]
  simp [value,bit,Nat.mul_comm]

/-! ## Index list and assembly -/

/-- Loop state `pairWords ctr acc`: append `ctr` to the list, extend `ctr`. -/
def idxStep : Word → Word :=
  pairWith (catF firstWord (constWord [true])) (catF secondWord (pairWith firstWord (constWord [])))

theorem idxStep_eq (c acc : Word) : idxStep (pairWords c acc)=pairWords (c++[true]) (acc++encodeList [c]) := by
  simp [idxStep,pairWith,catF_spec,constWord,encodeList]

theorem idx_loop : ∀(m : Nat) (c acc : Word), iter idxStep m (pairWords c acc)=
    pairWords (c++List.replicate m true) (acc++encodeList ((List.range m).map (fun j => c++List.replicate j true))) := by
  intro m
  induction m with
  | zero => intro c acc; simp [encodeList]
  | succ m ih =>
    intro c acc
    rw [iter_succ,idxStep_eq,ih]
    have e1 : c++[true]++List.replicate m true=c++List.replicate (m+1) true := by
      rw [List.append_assoc,List.replicate_succ,List.singleton_append]
    have e2 : (List.range (m+1)).map (fun j => c++List.replicate j true)=
        [c]++(List.range m).map (fun j => c++[true]++List.replicate j true) := by
      rw [List.range_succ_eq_map]
      simp only [List.map_cons,List.map_map,List.replicate_zero,List.append_nil,List.singleton_append]
      congr 1
      apply List.map_congr_left
      intro j _
      simp [List.replicate_succ]
    rw [e1,e2,encodeList_append,List.append_assoc]

theorem idxStep_iter_polyTime : PolyTime (iterateWord idxStep) := by
  apply iterateWord_polyTime_of_counter idxStep
    (pairWith_polyTime _ _ (catF_polyTime _ _ firstWord_polyTime (constWord_polyTime _))
      (catF_polyTime _ _ secondWord_polyTime (pairWith_polyTime _ _ firstWord_polyTime (constWord_polyTime _))))
    2 1
  · intro a; simp [idxStep,pairWith]
  · intro a; simp [idxStep,pairWith,catF_spec,constWord]
  · intro a; simp [idxStep,pairWith,catF_spec,constWord]; omega

/-- The two rows of index `iu`; input `pairWords cnfWord iu`. -/
def pairRowW : Word → Word :=
  pairWith (fun a => rowW (pairWords (pairWords (secondWord a) [false]) (firstWord a)))
    (pairWith (fun a => rowW (pairWords (pairWords (secondWord a) [true]) (firstWord a))) (constWord []))

theorem pairRowW_polyTime : PolyTime pairRowW := by
  have h := fun (b : Bool) => polyTime_comp (g:=rowW) rowW_polyTime
    (pairWith_polyTime (fun a => pairWords (secondWord a) [b]) firstWord
      (pairWith_polyTime _ _ secondWord_polyTime (constWord_polyTime _)) firstWord_polyTime)
  exact pairWith_polyTime _ _ (h false) (pairWith_polyTime _ _ (h true) (constWord_polyTime _))

/-- **The registered truth weights** from a registered compiled CNF. -/
def truthWOf (cnfW : Word → Word) : Word → Word :=
  fun x => catMapW (fun w => w) (mapWith pairRowW (pairWords (cnfW x)
    (secondWord (iterateWith idxStep (constWord (pairWords [] [])) vU x))))

theorem truthWOf_polyTime (cnfW : Word → Word) (h : PolyTime cnfW) : PolyTime (truthWOf cnfW) := by
  have hi : PolyTime (fun x => secondWord (iterateWith idxStep (constWord (pairWords [] [])) vU x)) :=
    polyTime_comp (g:=secondWord) secondWord_polyTime
      (iterateWith_polyTime _ _ _ idxStep_iter_polyTime (constWord_polyTime _) vU_polyTime)
  exact polyTime_comp (g:=catMapW (fun w => w)) (catMapW_polyTime _ polyTime_id 1 0 (fun x => by omega))
    (polyTime_comp (g:=mapWith pairRowW) (mapWith_polyTime _ pairRowW_polyTime)
      (pairWith_polyTime _ _ h hi))

theorem pairWeights_map (g : Nat → Nat × Nat) (l : List Nat) :
    SATWeights.pairWeights (l.map g)=l.flatMap (fun i => [(g i).1,(g i).2]) := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,List.flatMap_cons,← ih]
    rfl

theorem pairWeights_truthRows (vars : List Nat) (F : Complexity.SAT.CNF) :
    SATWeights.pairWeights (SATWeights.truthRows vars F)=
      vars.flatMap (fun i => [SATEncoding.truthWeight vars F i false,SATEncoding.truthWeight vars F i true]) :=
  pairWeights_map _ vars

theorem unitWeight_range (V i : Nat) (hi : i<V) : SATEncoding.variableUnitWeight (List.range V) i=8^i := by
  induction V with
  | zero => omega
  | succ V ih =>
    rw [SATEncoding.variableUnitWeight,List.range_succ,List.map_append,FiniteSum.value_append]
    by_cases h : i<V
    · have := ih h
      rw [SATEncoding.variableUnitWeight] at this
      simp [this,Radix.value,show V≠i by omega]
    · have hiV : i=V := by omega
      subst hiV
      have hz : Radix.value 8 ((List.range i).map (fun v => if v=i then 1 else 0))=0 := by
        have : ∀j, j∈List.range i → (if j=i then 1 else 0)=0 := by
          intro j hj; simp at hj; simp [show j≠i by omega]
        rw [List.map_congr_left this]
        clear this
        induction (List.range i) with
        | nil => rfl
        | cons a l ih2 => simp [Radix.value,ih2]
      simp [hz,Radix.value]

theorem encodeList_flatMap {α : Type} (l : List α) (F : α → List Word) :
    encodeList (l.flatMap F)=l.flatMap (fun a => encodeList (F a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,List.flatMap_cons,encodeList_append,ih]

theorem lr_flatMap {α : Type} (F : α → List Word) (G : α → List Nat) :
    ∀(l : List α), (∀a, a∈l → ListRel (fun w n => value w=n) (F a) (G a)) →
      ListRel (fun w n => value w=n) (l.flatMap F) (l.flatMap G) := by
  intro l
  induction l with
  | nil => intro _; exact ListRel.nil
  | cons a l ih =>
    intro h
    simp only [List.flatMap_cons]
    exact lr_append (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem paddedCompile_three (n : Nat) (f : Complexity.SAT.CNF) :
    Complexity.SAT.IsThreeCNF (CountingCNF.paddedCompile n f) := by
  intro c hc
  have hc' : c∈CountingCNF.compile n f++[[⟨n+CountingCNF.auxiliaryCount f,true⟩]] := hc
  simp only [List.mem_append,List.mem_singleton] at hc'
  rcases hc' with hc'|rfl
  · exact CountingCNF.compile_three n f c hc'
  · simp

/-- **`TruthSpec`** from the compiled-CNF specification. -/
theorem truthWOf_spec (cnfW : Word → Word) (h : CnfSpec cnfW) : TruthSpec (truthWOf cnfW) := by
  intro x src hx
  obtain ⟨cws,ec,rc⟩ := h x src hx
  obtain ⟨hn,_,ha⟩ := shape_counts x src hx
  have hV : (vU x).length=CountingCNF.targetVariables src.variables src.clauses := by
    simp [vU,SectionH.Reduction.SourceShape.catW_spec,constWord,hn,ha,CountingCNF.targetVariables]; omega
  have h3 := paddedCompile_three src.variables src.clauses
  have eidx : secondWord (iterateWith idxStep (constWord (pairWords [] [])) vU x)=
      encodeList ((List.range (vU x).length).map (fun j => List.replicate j true)) := by
    simp [iterateWith,constWord,idx_loop]
  refine ⟨(List.range (vU x).length).flatMap (fun j =>
      [rowW (pairWords (pairWords (List.replicate j true) [false]) (encodeList cws)),
       rowW (pairWords (pairWords (List.replicate j true) [true]) (encodeList cws))]),?_,?_⟩
  · have hp : ∀j : Nat, pairRowW (pairWords (encodeList cws) (List.replicate j true))=
        encodeList [rowW (pairWords (pairWords (List.replicate j true) [false]) (encodeList cws)),
          rowW (pairWords (pairWords (List.replicate j true) [true]) (encodeList cws))] := by
      intro j; simp [pairRowW,pairWith,constWord,encodeList]
    simp only [truthWOf,ec,eidx,mapWith_spec,List.map_map,catMapW_spec,encodeList_flatMap,
      List.flatMap_map,Function.comp_def,hp]
  · rw [pairWeights_truthRows,← hV]
    apply lr_flatMap
    intro j hj
    have hjV : j<(vU x).length := by simpa using hj
    have r := fun (b : Bool) => rowW_spec (List.replicate j true) b cws _ rc h3
    simp only [List.length_replicate] at r
    refine ListRel.cons ?_ (ListRel.cons ?_ ListRel.nil)
    · rw [r false,SATEncoding.truthWeight,hV,unitWeight_range _ _ (by rw [← hV]; exact hjV)]
    · rw [r true,SATEncoding.truthWeight,hV,unitWeight_range _ _ (by rw [← hV]; exact hjV)]

/-- The registered padded weights from a registered compiled CNF. -/
theorem weightsW_of_cnf (cnfW : Word → Word) (h : CnfSpec cnfW) (hp : PolyTime cnfW) :
    Reg.WeightsSpec (weightsWOf (truthWOf cnfW)) ∧ PolyTime (weightsWOf (truthWOf cnfW)) :=
  ⟨weightsWOf_spec _ (truthWOf_spec cnfW h),weightsWOf_polyTime _ (truthWOf_polyTime cnfW hp)⟩

end ConvexUnfolding.SectionI.Reg3
