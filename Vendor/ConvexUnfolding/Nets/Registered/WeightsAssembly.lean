module

public import ConvexUnfolding.Nets.Registered.Target
public import ConvexUnfolding.Nets.Registered.Tools

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered padded weights, from a registered list of truth weights

Module `ConvexUnfolding.Nets.Registered.WeightsAssembly`.

The padded weights of the unchanged compiler are
`srcWeights x = triples Q 1 bw` (`CountingSimplePadding.paddedWeights`, `Q = 4^(r+1)`), where
`bw = rawWeights (range V) F ++ [3·target (range V) F - (rawWeights (range V) F).sum]`
(`CountingBalance.correctedWeights`, `F = paddedCompile n f`, `M = |F|`), and
`rawWeights = pairWeights (truthRows (range V) F) ++ pairWeights (slackRows M)`.

Everything except the `2V` truth weights `pairWeights (truthRows (range V) F)` depends only on
`V`, `M` and the values of the other weights, so it is built here by registered programs:
* the slack weights `8^j, 2·8^j` (`j < M`) by a counter loop (`slackW`);
* the balancing weight `3·T_bal - Σ raw` by registered binary arithmetic (`balW`), with
  `T_bal = 4·ones8 M + 8^M·ones8 V` written as a bit pattern (as in `ConvexUnfolding.Nets.Registered.Target`);
* the separator triples `(Q·4^i, w_i, 2·Q·4^i)` by a counter loop (`tstep`), each power of two
  written as `0^e 1`.

Proved (all `PolyTime` on every input word):
* `weightsWOf_polyTime : PolyTime truthW → PolyTime (weightsWOf truthW)`;
* **`weightsWOf_spec : TruthSpec truthW → Reg.WeightsSpec (weightsWOf truthW)`**
.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg3

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList foldWord foldWord_spec foldWord_polyTime)
open ConvexUnfolding.SectionF.SignedRationalField (total total_value total_length totalOf
  totalOf_polyTime totalOf_spec productOf productOf_polyTime productOf_spec product_value
  differenceOf differenceOf_polyTime differenceOf_spec)
open ConvexUnfolding.SectionH.Reduction.SourceShape (catW_spec)
open ConvexUnfolding.SectionI.Reg (ListRel natBits natBits_value shiftW shiftW_spec shiftW_polyTime)

/-- The truth weights of the padded compiled CNF, as an encoded list of binary words
. -/
def TruthSpec (truthW : Word → Word) : Prop :=
  ∀x src, BinarySource.parse x=some src → ∃tws : List Word, truthW x=encodeList tws ∧
    ListRel (fun w n => value w=n) tws (SATWeights.pairWeights (SATWeights.truthRows
      (List.range (CountingCNF.targetVariables src.variables src.clauses))
      (CountingCNF.paddedCompile src.variables src.clauses)))

/-! ## Powers of two -/

/-- `2^e` as the word `0^e 1`. -/
def pw (e : Nat) : Word := List.replicate e false++[true]

theorem value_zeros (e : Nat) : value (List.replicate e false)=0 := by
  induction e with
  | zero => rfl
  | succ e ih => rw [List.replicate_succ,value,ih]; rfl

theorem value_pw (e : Nat) : value (pw e)=2^e := by
  rw [pw,value_append,value_zeros,List.length_replicate]; simp [value,bit]

/-- `pw |w|` from any word `w`. -/
def powTwoW : Word → Word := catF (shiftW (fun _ => false)) (constWord [true])

theorem powTwoW_eq (w : Word) : powTwoW w=pw w.length := by
  rw [powTwoW,catF_spec,shiftW_spec,pw]
  simp [constWord,List.map_const']

theorem powTwoW_polyTime : PolyTime powTwoW := catF_polyTime _ _ (shiftW_polyTime _) (constWord_polyTime _)

theorem lr_values {ws : List Word} {ns : List Nat} (h : ListRel (fun w n => value w=n) ws ns) :
    ws.map value=ns := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [hab,ih]

/-! ## Slack weights -/

/-- `0^e1, 0^(e+1)1, 0^(e+3)1, 0^(e+4)1, …` (`m` pairs). -/
def slackWords (e : Nat) : Nat → List Word
  | 0 => []
  | m+1 => pw e::pw (e+1)::slackWords (e+3) m

/-- Loop state `pairWords counter acc`. -/
def slackStep : Word → Word :=
  pairWith (catF firstWord (constWord [true,true,true]))
    (catF secondWord (pairWith (fun s => powTwoW (firstWord s))
      (pairWith (fun s => powTwoW (catF firstWord (constWord [true]) s)) (constWord []))))

theorem slackStep_eq (c acc : Word) : slackStep (pairWords c acc)=
    pairWords (c++[true,true,true]) (acc++encodeList [pw c.length,pw (c.length+1)]) := by
  simp [slackStep,pairWith,catF_spec,constWord,powTwoW_eq,encodeList]

theorem slackStep_polyTime : PolyTime slackStep :=
  pairWith_polyTime _ _ (catF_polyTime _ _ firstWord_polyTime (constWord_polyTime _))
    (catF_polyTime _ _ secondWord_polyTime (pairWith_polyTime _ _
      (polyTime_comp (g:=powTwoW) powTwoW_polyTime firstWord_polyTime)
      (pairWith_polyTime _ _ (polyTime_comp (g:=powTwoW) powTwoW_polyTime
        (catF_polyTime _ _ firstWord_polyTime (constWord_polyTime _))) (constWord_polyTime _))))

theorem slack_loop : ∀(m : Nat) (c acc : Word), iter slackStep m (pairWords c acc)=
    pairWords (c++List.replicate (3*m) true) (acc++encodeList (slackWords c.length m)) := by
  intro m
  induction m with
  | zero => intro c acc; simp [slackWords,encodeList]
  | succ m ih =>
    intro c acc
    rw [iter_succ,slackStep_eq,ih]
    have e1 : c++[true,true,true]++List.replicate (3*m) true=c++List.replicate (3*(m+1)) true := by
      rw [List.append_assoc]; congr 1
    rw [e1]
    congr 1
    rw [List.append_assoc,← encodeList_append]
    simp [slackWords]

theorem slackStep_iter_polyTime : PolyTime (iterateWord slackStep) := by
  apply iterateWord_polyTime_of_counter slackStep slackStep_polyTime 6 10
  · intro a; simp [slackStep,pairWith]
  · intro a; simp [slackStep,pairWith,catF_spec,constWord]
  · intro a
    simp only [slackStep,pairWith,secondWord_pair,catF_spec,constWord,powTwoW_eq,pw,
      pairWords_len,List.length_append,List.length_cons,List.length_nil,List.length_replicate]
    omega

/-- The `2M` slack weights from a unary `M`. -/
def slackWOf (mUf : Word → Word) : Word → Word :=
  fun x => secondWord (iterateWith slackStep (constWord (pairWords [] [])) mUf x)

theorem slackWOf_polyTime (mUf : Word → Word) (h : PolyTime mUf) : PolyTime (slackWOf mUf) :=
  polyTime_comp (g:=secondWord) secondWord_polyTime
    (iterateWith_polyTime _ _ _ slackStep_iter_polyTime (constWord_polyTime _) h)

theorem slackWOf_eq (mUf : Word → Word) (x : Word) :
    slackWOf mUf x=encodeList (slackWords 0 (mUf x).length) := by
  simp [slackWOf,iterateWith,constWord,slack_loop]

theorem scaleRows_scaleRows (a b : Nat) (rows : List (Nat × Nat)) :
    SATWeights.scaleRows a (SATWeights.scaleRows b rows)=SATWeights.scaleRows (a*b) rows := by
  simp only [SATWeights.scaleRows,List.map_map]
  apply List.map_congr_left
  intro w _
  simp [Nat.mul_assoc]

theorem scaleRows_one (rows : List (Nat × Nat)) : SATWeights.scaleRows 1 rows=rows := by
  simp [SATWeights.scaleRows]

theorem slackWords_rep : ∀(m e : Nat), ListRel (fun w n => value w=n) (slackWords e m)
    (SATWeights.pairWeights (SATWeights.scaleRows (2^e) (SATWeights.slackRows m))) := by
  intro m
  induction m with
  | zero => intro e; exact ListRel.nil
  | succ m ih =>
    intro e
    rw [SATWeights.slackRows_succ]
    have h := ih (e+3)
    rw [show (2:Nat)^(e+3)=2^e*8 by rw [Nat.pow_add],← scaleRows_scaleRows] at h
    refine ListRel.cons ?_ (ListRel.cons ?_ h)
    · simp [value_pw]
    · simp [value_pw,Nat.pow_succ]

/-! ## Sum and balancer -/

/-- Binary sum of the values of an encoded list. -/
def sumW : Word → Word := fun w => foldWord (totalOf firstWord secondWord) (pairWords [] w)

theorem foldl_total (xs : List Word) (acc : Word) :
    value (xs.foldl (fun a x => totalOf firstWord secondWord (pairWords a x)) acc)=
      value acc+(xs.map value).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,totalOf_spec,firstWord_pair,secondWord_pair,total_value]
    simp; omega

theorem sumW_value (xs : List Word) : value (sumW (encodeList xs))=(xs.map value).sum := by
  rw [sumW,foldWord_spec,foldl_total]; simp [value]

theorem sumW_polyTime : PolyTime sumW := by
  have hf := foldWord_polyTime (totalOf firstWord secondWord)
    (totalOf_polyTime _ _ firstWord_polyTime secondWord_polyTime) 1 1 (fun acc x => by
      rw [totalOf_spec,firstWord_pair,secondWord_pair]
      have := total_length acc x
      omega)
  exact polyTime_comp (g:=foldWord _) hf (pairWith_polyTime _ _ (constWord_polyTime _) polyTime_id)

/-- `T_bal = 4·ones8 M + 8^M·ones8 V` (the target of the balanced instance). -/
def tbW : Word → Word := catF (blockOf [false,false,true] mU) (blockOf [true,false,false] vU)

theorem tbW_polyTime : PolyTime tbW :=
  catF_polyTime _ _ (blockOf_polyTime _ _ mU_polyTime) (blockOf_polyTime _ _ vU_polyTime)

theorem tbW_value (x : Word) : value (tbW x)=4*ones8 (mU x).length+8^(mU x).length*ones8 (vU x).length := by
  rw [tbW,catF_spec,value_append,blockOf_spec,blockOf_spec,value_rep001,value_rep100,
    flatten_replicate_length]
  simp only [List.length_cons,List.length_nil]
  rw [show (mU x).length*(0+1+1+1)=3*(mU x).length by omega,Nat.pow_mul]

/-! ## The separator triples -/

/-- Loop state `pairWords (pairWords counter rest) acc`. -/
def tstep : Word → Word :=
  pairWith (pairWith (catF (fun a => firstWord (firstWord a)) (constWord [true,true]))
      (fun a => secondWord (secondWord (firstWord a))))
    (catF secondWord (pairWith (fun a => powTwoW (firstWord (firstWord a)))
      (pairWith (fun a => firstWord (secondWord (firstWord a)))
        (pairWith (fun a => powTwoW (catF (fun a => firstWord (firstWord a)) (constWord [true]) a))
          (constWord [])))))

theorem tstep_eq (c w rest acc : Word) : tstep (pairWords (pairWords c (pairWords w rest)) acc)=
    pairWords (pairWords (c++[true,true]) rest) (acc++encodeList [pw c.length,w,pw (c.length+1)]) := by
  simp [tstep,pairWith,catF_spec,constWord,powTwoW_eq,encodeList]

theorem tstep_polyTime : PolyTime tstep := by
  have ff : PolyTime (fun a => firstWord (firstWord a)) := firstWord_polyTime.comp firstWord_polyTime
  exact pairWith_polyTime _ _
    (pairWith_polyTime _ _ (catF_polyTime _ _ ff (constWord_polyTime _))
      (secondWord_polyTime.comp (secondWord_polyTime.comp firstWord_polyTime)))
    (catF_polyTime _ _ secondWord_polyTime (pairWith_polyTime _ _
      (polyTime_comp (g:=powTwoW) powTwoW_polyTime ff)
      (pairWith_polyTime _ _ (firstWord_polyTime.comp (secondWord_polyTime.comp firstWord_polyTime))
        (pairWith_polyTime _ _ (polyTime_comp (g:=powTwoW) powTwoW_polyTime
          (catF_polyTime _ _ ff (constWord_polyTime _))) (constWord_polyTime _)))))

theorem tstep_iter_polyTime : PolyTime (iterateWord tstep) := by
  apply iterateWord_polyTime_of_counter tstep tstep_polyTime 6 10
  · intro a; simp [tstep,pairWith]
  · intro a
    have h1 := pairShape' (firstWord a)
    have h2 := Reg.pairShape (secondWord (firstWord a))
    simp only [tstep,pairWith,firstWord_pair,catF_spec,constWord,pairWords_len,List.length_append,
      List.length_cons,List.length_nil]
    omega
  · intro a
    have h1 := pairShape' (firstWord a)
    have h2 := Reg.pairShape (secondWord (firstWord a))
    simp only [tstep,pairWith,secondWord_pair,catF_spec,constWord,powTwoW_eq,pw,pairWords_len,
      List.length_append,List.length_cons,List.length_nil,List.length_replicate]
    omega

theorem triples_loop (Q : Nat) : ∀(ws : List Word) (vals : List Nat), ListRel (fun w n => value w=n) ws vals →
    ∀(c acc : Word) (k : Nat), Q*k=2^c.length → ∃out : List Word,
      iter tstep ws.length (pairWords (pairWords c (encodeList ws)) acc)=
        pairWords (pairWords (c++List.replicate (2*ws.length) true) []) (acc++encodeList out) ∧
      ListRel (fun w n => value w=n) out (CountingSimplePadding.triples Q k vals) := by
  intro ws vals h
  induction h with
  | nil =>
    intro c acc k _
    exact ⟨[],by simp [encodeList],ListRel.nil⟩
  | @cons w v ws vals hwv _ ih =>
    intro c acc k hk
    have hk4 : Q*(4*k)=2^(c++[true,true]).length := by
      rw [List.length_append,Nat.pow_add,← hk]
      show Q*(4*k)=Q*k*2^2
      rw [Nat.mul_assoc,Nat.mul_comm k]
    obtain ⟨out,e1,e2⟩ := ih (c++[true,true]) (acc++encodeList [pw c.length,w,pw (c.length+1)]) (4*k) hk4
    refine ⟨[pw c.length,w,pw (c.length+1)]++out,?_,?_⟩
    · rw [List.length_cons,iter_succ]
      show iter tstep ws.length (tstep (pairWords (pairWords c (pairWords w (encodeList ws))) acc))=_
      rw [tstep_eq,e1,List.append_assoc,encodeList_append,List.append_assoc]
      congr 3
    · refine ListRel.cons ?_ (ListRel.cons hwv (ListRel.cons ?_ e2))
      · rw [value_pw,hk]
      · rw [value_pw,Nat.pow_succ,← hk,Nat.mul_comm (Q*k) 2,← Nat.mul_assoc]

/-! ## Assembly -/

/-- Raw weights: truth weights, then slack weights. -/
def rawWOf (truthW : Word → Word) : Word → Word := catF truthW (slackWOf mU)

/-- The balancing weight `3·T_bal - Σ raw`. -/
def balWOf (truthW : Word → Word) : Word → Word :=
  differenceOf (productOf (constWord (natBits 3)) tbW) (fun x => sumW (rawWOf truthW x))

/-- The balanced weights `raw ++ [balancer]`. -/
def bwWOf (truthW : Word → Word) : Word → Word :=
  catF (rawWOf truthW) (pairWith (balWOf truthW) (constWord []))

/-- Initial triples state: counter `1^(2r+2)`, the balanced weights, empty output. -/
def tinitOf (truthW : Word → Word) : Word → Word :=
  pairWith (pairWith (catF rU (catF rU (constWord [true,true]))) (bwWOf truthW)) (constWord [])

/-- **The registered padded weights**, given a registered truth-weight list. -/
def weightsWOf (truthW : Word → Word) : Word → Word :=
  fun x => secondWord (iterateWith tstep (tinitOf truthW) rU x)

theorem weightsWOf_polyTime (truthW : Word → Word) (h : PolyTime truthW) : PolyTime (weightsWOf truthW) := by
  have hraw : PolyTime (rawWOf truthW) := catF_polyTime _ _ h (slackWOf_polyTime _ mU_polyTime)
  have hbal : PolyTime (balWOf truthW) :=
    differenceOf_polyTime _ _ (productOf_polyTime _ _ (constWord_polyTime _) tbW_polyTime)
      (polyTime_comp (g:=sumW) sumW_polyTime hraw)
  have hbw : PolyTime (bwWOf truthW) :=
    catF_polyTime _ _ hraw (pairWith_polyTime _ _ hbal (constWord_polyTime _))
  have hinit : PolyTime (tinitOf truthW) :=
    pairWith_polyTime _ _ (pairWith_polyTime _ _ (catF_polyTime _ _ rU_polyTime
      (catF_polyTime _ _ rU_polyTime (constWord_polyTime _))) hbw) (constWord_polyTime _)
  exact polyTime_comp (g:=secondWord) secondWord_polyTime
    (iterateWith_polyTime _ _ _ tstep_iter_polyTime hinit rU_polyTime)

theorem pairWeights_append (a b : List (Nat × Nat)) :
    SATWeights.pairWeights (a++b)=SATWeights.pairWeights a++SATWeights.pairWeights b := by
  induction a with
  | nil => rfl
  | cons p a ih => simp [SATWeights.pairWeights,ih]

/-- **`WeightsSpec`** from the truth-weight specification. -/
theorem weightsWOf_spec (truthW : Word → Word) (ht : TruthSpec truthW) : Reg.WeightsSpec (weightsWOf truthW) := by
  intro x src hx
  obtain ⟨tws,etw,rtw⟩ := ht x src hx
  obtain ⟨hn,hm,ha⟩ := shape_counts x src hx
  -- abbreviations
  have hV : (vU x).length=CountingCNF.targetVariables src.variables src.clauses := by
    simp [vU,catW_spec,constWord,hn,ha,CountingCNF.targetVariables]; omega
  have hM : (mU x).length=(CountingCNF.paddedCompile src.variables src.clauses).length := by
    rw [CountingCNF.paddedCompile_length]; simp [mU,catW_spec,constWord,hm,ha]; omega
  -- raw weights
  have hslack := slackWords_rep (mU x).length 0
  rw [Nat.pow_zero,scaleRows_one] at hslack
  have hraw : rawWOf truthW x=encodeList (tws++slackWords 0 (mU x).length) := by
    rw [rawWOf,catF_spec,etw,slackWOf_eq,encodeList_append]
  have rraw : ListRel (fun w n => value w=n) (tws++slackWords 0 (mU x).length)
      (SATWeights.rawWeights (List.range (CountingCNF.targetVariables src.variables src.clauses))
        (CountingCNF.paddedCompile src.variables src.clauses)) := by
    show ListRel _ _ (SATWeights.pairWeights (SATWeights.truthRows
      (List.range (CountingCNF.targetVariables src.variables src.clauses))
      (CountingCNF.paddedCompile src.variables src.clauses)++
        SATWeights.slackRows (CountingCNF.paddedCompile src.variables src.clauses).length))
    rw [pairWeights_append,← hM]
    exact lr_append rtw hslack
  -- balancer
  have hbal : value (balWOf truthW x)=CountingSource.correctedBalancer
      (List.range (CountingCNF.targetVariables src.variables src.clauses))
      (CountingCNF.paddedCompile src.variables src.clauses) := by
    rw [balWOf,differenceOf_spec,ConvexUnfolding.TargetRuntime.BinaryArithmetic.subtract_value,
      productOf_spec,product_value,hraw,sumW_value,lr_values rraw,tbW_value]
    simp only [constWord,natBits_value]
    rw [CountingSource.correctedBalancer,SATWeights.target_eq]
    have hvb : SATWeights.variableBlock (List.range (CountingCNF.targetVariables src.variables src.clauses))
        (CountingCNF.paddedCompile src.variables src.clauses)=
        8^(CountingCNF.paddedCompile src.variables src.clauses).length*
          ones8 (CountingCNF.targetVariables src.variables src.clauses) := by
      rw [SATWeights.variableBlock,List.length_range]; rfl
    have hcu : SATWeights.clauseUnit (CountingCNF.paddedCompile src.variables src.clauses)=
        ones8 (CountingCNF.paddedCompile src.variables src.clauses).length := rfl
    rw [hvb,hcu,← hV,← hM]
    omega
  -- balanced weights
  have hbw : bwWOf truthW x=encodeList ((tws++slackWords 0 (mU x).length)++[balWOf truthW x]) := by
    rw [bwWOf,catF_spec,hraw,encodeList_append (tws++slackWords 0 (mU x).length) [balWOf truthW x]]
    rfl
  have rbw : ListRel (fun w n => value w=n) ((tws++slackWords 0 (mU x).length)++[balWOf truthW x])
      (CountingCNF.balancedWeights src.variables src.clauses) :=
    lr_append rraw (ListRel.cons hbal ListRel.nil)
  -- triples
  have hlen0 := ListRel.length_eq rbw
  have hlen := hlen0
  rw [CountingCNF.balancedWeights_length] at hlen
  have hr : (rU x).length=((tws++slackWords 0 (mU x).length)++[balWOf truthW x]).length := by
    rw [hlen]; simp [rU,vU,mU,catW_spec,constWord,hn,hm,ha]; omega
  have hbwl : (CountingCNF.balancedWeights src.variables src.clauses).length=(rU x).length := by
    rw [hr,hlen0]
  have hc : (CountingSimplePadding.defaultRadix (CountingCNF.balancedWeights src.variables src.clauses))*1=
      2^(catF rU (catF rU (constWord [true,true])) x).length := by
    have e : (catF rU (catF rU (constWord [true,true])) x).length=2*((rU x).length+1) := by
      simp [catF_spec,constWord]; omega
    rw [CountingSimplePadding.defaultRadix,e,hbwl,Nat.mul_one,show (4:Nat)=2^2 from rfl,← Nat.pow_mul]
  obtain ⟨out,e1,e2⟩ := triples_loop _ _ _ rbw (catF rU (catF rU (constWord [true,true])) x) [] 1 hc
  refine ⟨out,?_,?_⟩
  · simp only [weightsWOf,iterateWith,tinitOf,pairWith,constWord]
    rw [hbw,hr,e1]
    simp
  · rw [Interface.srcWeights_of_parse hx]
    exact e2

end ConvexUnfolding.SectionI.Reg3
