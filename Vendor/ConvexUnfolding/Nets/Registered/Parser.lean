module

public import ConvexUnfolding.Nets.Registered.Target
public import ConvexUnfolding.Nets.Registered.Tools

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered CNS source clauses with their literals

Module `ConvexUnfolding.Nets.Registered.Parser`.

This module runs the same front end with records that keep the data:

* literal record `litRec2`: item `pairWords [positive] v`, `v` the canonical binary variable
  index read by the registered Elias-gamma decoder (`gVal`); linear in its input;
* clause record `clauseRec2`: item the encoded list of the literal items, in order (the literal
  loop's accumulator reversed by `Reg.revListW`). For `recordLoop_polyTime` the item is guarded at
  `6·|input|` (`guard6`); on a successful parse the guard never bites, because every literal
  consumes at least `1 + |v|` source bits (`lit_consume`, from
  `RegisteredBinaryGamma.wordFunction_decodes`) and a clause has at most `rest/2` literals;
* the top level is the (magic, unary variable count, gamma clause count) with the clause
  loop over `clauseRec2`; `srcClausesW` reverses the clause accumulator.

Proved (every `PolyTime` on all input words):
* `srcClausesW_polyTime : PolyTime srcClausesW`;
* **`srcClausesW_spec`**: on every valid word,
  `srcClausesW x = encodeList cws ∧ ListRel ClauseRep2 cws src.clauses`, where a clause word is the
  encoded list of literal words `pairWords [l.positive] v` with `value v = l.var`, `v` canonical;
* `mN_spec`: `mN x = unary src.variables` on valid words.

Only the success path is analysed: nothing is claimed about `srcClausesW` on malformed words
except `PolyTime`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg3

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.SignedRationalField
open ConvexUnfolding.SectionG.HullIndexing
open ConvexUnfolding.SectionG.HullScanTools
open ConvexUnfolding.SectionG.StreamTools
open ConvexUnfolding.SectionG.StreamRecords
open ConvexUnfolding.SectionG.HullStreams
open ConvexUnfolding.SectionH.Reduction.SourceShape
open ConvexUnfolding.SectionI.Reg (ListRel lenW lenW_value lenW_polyTime revListW revListW_spec
  revListW_polyTime)

/-! ## Literal words -/

/-- A source literal word: `pairWords [positive] v`, `v` canonical binary with value `var`. -/
def LitRep2 (lw : Word) (l : Complexity.SAT.Literal) : Prop :=
  ∃v, lw=pairWords [l.positive] v ∧ value v=l.var ∧ BinaryArithmetic.Canonical v

/-- A source clause word: the encoded list of its literal words. -/
def ClauseRep2 (cw : Word) (c : Complexity.SAT.Clause) : Prop :=
  ∃lws, cw=encodeList lws ∧ ListRel LitRep2 lws c

theorem listRel_of_repList {α : Type} {R : Word → α → Prop} {ws : List Word} {xs : List α}
    (h : RepList R ws xs) : ListRel R ws xs := by
  induction h with
  | nil => exact ListRel.nil
  | cons hw _ ih => exact ListRel.cons hw ih

/-! ## Literal records with items -/

def litItem : Word → Word := pairWith (fun w => headIs false (secondWord w)) (fun w => gVal (lG w))

/-- Literal record keeping `(positive, var)`. -/
def litRec2 : Word → Word := pairWith litTag (pairWith litItem (guardSuf lSuf))

theorem litItem_polyTime : PolyTime litItem :=
  pairWith_polyTime _ _ (polyTime_comp (g:=headIs false) (headIs_polyTime false) secondWord_polyTime)
    (polyTime_comp (g:=gVal) gVal_polyTime lG_polyTime)

theorem litRec2_polyTime : PolyTime litRec2 :=
  pairWith_polyTime _ _ litTag_polyTime
    (pairWith_polyTime _ _ litItem_polyTime (guardSuf_polyTime _ lSuf_polyTime))

theorem litRec2_length (w : Word) : (litRec2 w).length≤5*w.length+14 := by
  have h1 := guardSuf_length lSuf w
  have h2 : (gVal (lG w)).length≤2*w.length+2 := by
    have a := (gamma_length (RegisteredWordViews.tailWord (secondWord w))).1
    have b : (gVal (lG w)).length≤(lG w).length := by
      simp only [gVal]
      exact Nat.le_trans (firstWord_length_le _) (by simp [RegisteredWordViews.tailWord])
    have c : (RegisteredWordViews.tailWord (secondWord w)).length≤w.length := by
      simp only [RegisteredWordViews.tailWord,List.length_tail]
      have := secondWord_length_le w; omega
    have a' : (lG w).length≤2*(RegisteredWordViews.tailWord (secondWord w)).length+2 := a
    omega
  have h3 : (headIs false (secondWord w)).length=1 := by simp [headIs_spec]
  simp only [litRec2,litItem,pairWith,pairWords_len,litTag_length,h3]
  omega

theorem litRec2_suffix (w : Word) : (suffixOfR (litRec2 w)).length≤w.length := by
  simpa [suffixOfR,litRec2,pairWith] using guardSuf_length lSuf w

theorem litRec2_ok (w : Word) (l : Complexity.SAT.Literal) (t : Word)
    (h : liftCtx BinarySource.parseLiteral w=some (l,t)) :
    tagOfR (litRec2 w)=[true] ∧ suffixOfR (litRec2 w)=t ∧ LitRep2 (itemOfR (litRec2 w)) l := by
  have hold := litRec_ok w l t h
  cases hq : BinarySource.parseLiteral (firstWord w).length (secondWord w) with
  | none => simp [liftCtx,hq] at h
  | some r =>
    rcases r with ⟨l',t0⟩
    simp only [liftCtx,hq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    obtain ⟨neg,bits,hs,hn,_⟩ := lit_some _ _ l' t0 hq
    obtain ⟨v,hw,hv,hc,_⟩ := BinaryGamma.wordFunction_decodes bits l'.var t0 hn
    have eG : lG w=BinaryGamma.wordFunction bits := by
      simp [lG,RegisteredWordViews.tailWord,hs]
    have hpos : l'.positive=!neg := by
      cases hp : BinaryTarget.parseNat bits with
      | none => simp [hp] at hn
      | some p =>
        rcases p with ⟨i,tl⟩
        unfold BinarySource.parseLiteral at hq
        rw [hs] at hq
        simp only [hp] at hq
        by_cases hi : i<(firstWord w).length
        · simp [hi] at hq
          obtain ⟨h1,_⟩ := hq
          rw [← h1]
        · simp [hi] at hq
    refine ⟨?_,?_,?_⟩
    · have := hold.1; simpa [tagOfR,litRec2,litRec,pairWith] using this
    · have := hold.2.1; simpa [suffixOfR,litRec2,litRec,pairWith] using this
    · refine ⟨v,?_,hv,hc⟩
      simp only [itemOfR,litRec2,pairWith,secondWord_pair,firstWord_pair,litItem,headIs_spec,hs,eG,hw,
        gVal,RegisteredWordViews.tailWord,List.tail_cons,firstWord_pair,hpos]
      cases neg <;> simp

/-- Every literal consumes at least `1 + |v|` bits, for any canonical `v` of its index. -/
theorem lit_consume (n : Nat) (s : Word) (l : Complexity.SAT.Literal) (t : Word)
    (h : BinarySource.parseLiteral n s=some (l,t)) (v : Word) (hc : BinaryArithmetic.Canonical v)
    (hv : value v=l.var) : v.length+1+t.length≤s.length := by
  obtain ⟨neg,bits,hs,hn,_⟩ := lit_some n s l t h
  obtain ⟨v',_,hv',_,hlen⟩ := BinaryGamma.wordFunction_decodes bits l.var t hn
  have hle : v.length≤v'.length :=
    BinaryArithmetic.canonical_length_of_value_lt v v'.length hc
      (by rw [hv,← hv']; exact BinaryArithmetic.value_lt_pow_length v')
  subst hs
  simp only [List.length_cons]
  omega

theorem lits_consume (n : Nat) : ∀(k : Nat) (s : Word) (cl : Complexity.SAT.Clause) (t : Word) (ws : List Word),
    BinaryTarget.readMany (BinarySource.parseLiteral n) k s=some (cl,t) → ListRel LitRep2 ws cl →
      (encodeList ws).length+2*t.length≤5*k+2*s.length := by
  intro k
  induction k with
  | zero =>
    intro s cl t ws h hr
    simp only [BinaryTarget.readMany,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    cases hr
    simp [encodeList]
  | succ k ih =>
    intro s cl t ws h hr
    cases hp : BinarySource.parseLiteral n s with
    | none => simp [BinaryTarget.readMany,hp] at h
    | some first =>
      rcases first with ⟨l,rest⟩
      cases hm : BinaryTarget.readMany (BinarySource.parseLiteral n) k rest with
      | none => simp [BinaryTarget.readMany,hp,hm] at h
      | some result =>
        rcases result with ⟨cl',t'⟩
        simp [BinaryTarget.readMany,hp,hm] at h
        rcases h with ⟨rfl,rfl⟩
        cases hr with
        | @cons w l0 ws' cl0 hw hr' =>
          obtain ⟨v,rfl,hv,hc⟩ := hw
          have e1 := ih rest cl' _ ws' hm hr'
          have e2 := lit_consume n s l rest hp v hc hv
          simp only [encodeList,pairWords_len,List.length_cons,List.length_nil] at e1 ⊢
          omega

/-! ## Clause records with items -/

def cL2 (w : Word) : Word := recordLoop litRec2 (pairWith (pairWith firstWord cR) cU w)
def cSuf2 (w : Word) : Word := firstWord (secondWord (cL2 w))
def cAcc2 (w : Word) : Word := secondWord (secondWord (cL2 w))

def clauseTag2 : Word → Word :=
  combine (· && ·) (fun w => gTag (cG w))
    (combine (· && ·) (countOk twoW cK cR) (combine (· && ·) (fun w => firstWord (cL2 w)) (fitW cSuf2)))

/-- `[decide (|f w| ≤ 6·|w|)]`. -/
def fit6 (f : Word → Word) : Word → Word :=
  combine (fun a _ => !a) (lessOf (fun w => lenW (w++w++w++w++w++w)) (fun w => lenW (f w)))
    (lessOf (fun w => lenW (w++w++w++w++w++w)) (fun w => lenW (f w)))

theorem fit6_spec (f : Word → Word) (w : Word) : fit6 f w=[decide ((f w).length≤6*w.length)] := by
  simp only [fit6,combine_spec,lessOf_spec,lenW_value,List.headD_cons,List.length_append]
  by_cases h : (f w).length≤6*w.length
  · have : ¬(w.length+w.length+w.length+w.length+w.length+w.length<(f w).length) := by omega
    simp [h,this]
  · have : w.length+w.length+w.length+w.length+w.length+w.length<(f w).length := by omega
    simp [h,this]

theorem fit6_polyTime (f : Word → Word) (hf : PolyTime f) : PolyTime (fit6 f) := by
  have h6 : PolyTime (fun w : Word => w++w++w++w++w++w) := by
    have cat := fun (f g : Word → Word) (hf : PolyTime f) (hg : PolyTime g) => catF_polyTime f g hf hg
    have := cat _ _ (cat _ _ (cat _ _ (cat _ _ (cat _ _ polyTime_id polyTime_id) polyTime_id) polyTime_id)
      polyTime_id) polyTime_id
    exact polyTime_congr (fun w => by simp [catF_spec]) this
  have h := lessOf_polyTime _ _ (polyTime_comp (g:=lenW) lenW_polyTime h6)
    (polyTime_comp (g:=lenW) lenW_polyTime hf)
  exact combine_polyTime _ _ _ h h

/-- `f w` if it has at most `6·|w|` cells, else `[]`. -/
def guard6 (f : Word → Word) : Word → Word := condWord (fit6 f) f (constWord [])

theorem guard6_length (f : Word → Word) (w : Word) : (guard6 f w).length≤6*w.length := by
  rw [guard6,condWord_spec,fit6_spec]
  by_cases h : (f w).length≤6*w.length <;> simp [h,constWord]

theorem guard6_fit (f : Word → Word) (w : Word) (h : (f w).length≤6*w.length) : guard6 f w=f w := by
  rw [guard6,condWord_spec,fit6_spec]; simp [h]

theorem guard6_polyTime (f : Word → Word) (hf : PolyTime f) : PolyTime (guard6 f) :=
  condWord_polyTime _ _ _ (fit6_polyTime f hf) hf (constWord_polyTime _)

def clauseItem2 : Word → Word := guard6 (fun w => revListW (cAcc2 w))

/-- Clause record keeping the literal words. -/
def clauseRec2 : Word → Word := pairWith clauseTag2 (pairWith clauseItem2 (guardSuf cSuf2))

theorem cL2_polyTime : PolyTime cL2 :=
  polyTime_comp (g:=recordLoop litRec2)
    (recordLoop_polyTime litRec2 litRec2_polyTime 5 14 litRec2_length litRec2_suffix)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ firstWord_polyTime cR_polyTime) cU_polyTime)
theorem cSuf2_polyTime : PolyTime cSuf2 :=
  polyTime_comp (g:=fun v => firstWord (secondWord v)) (firstWord_polyTime.comp secondWord_polyTime)
    cL2_polyTime
theorem cAcc2_polyTime : PolyTime cAcc2 :=
  polyTime_comp (g:=fun v => secondWord (secondWord v)) (secondWord_polyTime.comp secondWord_polyTime)
    cL2_polyTime

theorem clauseTag2_polyTime : PolyTime clauseTag2 :=
  combine_polyTime _ _ _ (polyTime_comp (g:=gTag) gTag_polyTime cG_polyTime)
    (combine_polyTime _ _ _ (countOk_polyTime _ _ _ cK_polyTime cR_polyTime)
      (combine_polyTime _ _ _ (polyTime_comp (g:=firstWord) firstWord_polyTime cL2_polyTime)
        (fitW_polyTime _ cSuf2_polyTime)))

theorem clauseRec2_polyTime : PolyTime clauseRec2 :=
  pairWith_polyTime _ _ clauseTag2_polyTime
    (pairWith_polyTime _ _
      (guard6_polyTime _ (polyTime_comp (g:=revListW) revListW_polyTime cAcc2_polyTime))
      (guardSuf_polyTime _ cSuf2_polyTime))

theorem clauseTag2_length (w : Word) : (clauseTag2 w).length=1 := by simp [clauseTag2,combine_spec]

theorem clauseRec2_length (w : Word) : (clauseRec2 w).length≤13*w.length+4 := by
  have h1 := guardSuf_length cSuf2 w
  have h2 := guard6_length (fun w => revListW (cAcc2 w)) w
  simp only [clauseRec2,clauseItem2,pairWith,pairWords_len,clauseTag2_length]
  omega

theorem clauseRec2_suffix (w : Word) : (suffixOfR (clauseRec2 w)).length≤w.length := by
  simpa [suffixOfR,clauseRec2,pairWith] using guardSuf_length cSuf2 w

theorem cL2_eq (w : Word) : cL2 w=iter (loopStep litRec2) (min (value (cK w)) (cR w).length)
    (pairWords [true] (pairWords (pairWords (firstWord w) (cR w)) [])) := by
  rw [cL2,pairWith,pairWith,recordLoop_eq,cU_eq,unary_length]

theorem lit_hok2 : ∀s x t, liftCtx BinarySource.parseLiteral s=some (x,t) →
    tagOfR (litRec2 s)=[true] ∧ suffixOfR (litRec2 s)=t ∧ LitRep2 (itemOfR (litRec2 s)) x :=
  fun s x t h => litRec2_ok s x t h

theorem clauseRec2_ok (w : Word) (cl : Complexity.SAT.Clause) (t : Word)
    (h : liftCtx BinarySource.parseClause w=some (cl,t)) :
    tagOfR (clauseRec2 w)=[true] ∧ suffixOfR (clauseRec2 w)=t ∧ ClauseRep2 (itemOfR (clauseRec2 w)) cl := by
  cases hq : BinarySource.parseClause (firstWord w).length (secondWord w) with
  | none => simp [liftCtx,hq] at h
  | some r =>
    rcases r with ⟨cl',t0⟩
    simp only [liftCtx,hq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    obtain ⟨k,rest,hk,hb,hr⟩ := clause_some _ _ cl' t0 hq
    obtain ⟨t1,v1,r1⟩ := gamma_ok (secondWord w) k rest hk
    have eT : gTag (cG w)=[true] := t1
    have eK : value (cK w)=k := v1
    have eR : cR w=rest := r1
    have h2 : k*2≤rest.length := count_le (by decide) hb
    have hmin : min (value (cK w)) (cR w).length=k := by rw [eK,eR]; omega
    obtain ⟨ws,hws,hit⟩ := recordLoop_some litRec2 (liftCtx BinarySource.parseLiteral) LitRep2 lit_hok2 k
      (pairWords (firstWord w) rest) cl' (pairWords (firstWord w) t0) []
      (by rw [readMany_ctx,hr]; rfl)
    have eL : cL2 w=pairWords [true] (pairWords (pairWords (firstWord w) t0) (encodeList (ws.reverse++[]))) := by
      rw [cL2_eq,hmin,eR]; exact hit
    have eSuf : cSuf2 w=pairWords (firstWord w) t0 := by simp [cSuf2,eL]
    have eAcc : revListW (cAcc2 w)=encodeList ws := by
      simp [cAcc2,eL,revListW_spec]
    have hsuf := readMany_suffix _ (lit_consumes ((firstWord w).length)) k rest cl' t0 hr
    have hc := BinaryTarget.parseNat_consumes (secondWord w) k rest hk
    have hrep := repair_length w
    have hfit : (cSuf2 w).length≤w.length := by
      rw [eSuf]
      simp only [Complexity.pairWords_length] at hrep ⊢
      omega
    have hrl := listRel_of_repList hws
    have hcons := lits_consume _ k rest cl' t0 ws hr hrl
    have hfit6 : (revListW (cAcc2 w)).length≤6*w.length := by
      rw [eAcc]
      simp only [Complexity.pairWords_length] at hrep
      omega
    refine ⟨?_,?_,?_⟩
    · simp only [tagOfR,clauseRec2,pairWith,firstWord_pair,clauseTag2,combine_spec,countOk_spec,
        fitW_spec,eT,eK,eR,twoW_value,eL]
      simp [h2,hfit]
    · simp only [suffixOfR,clauseRec2,pairWith,secondWord_pair]
      rw [guardSuf_fit _ _ hfit,eSuf]
    · simp only [itemOfR,clauseRec2,pairWith,secondWord_pair,firstWord_pair,clauseItem2]
      rw [guard6_fit (fun w => revListW (cAcc2 w)) w hfit6,eAcc]
      exact ⟨ws,rfl,hrl⟩

theorem clause_hok2 : ∀s x t, liftCtx BinarySource.parseClause s=some (x,t) →
    tagOfR (clauseRec2 s)=[true] ∧ suffixOfR (clauseRec2 s)=t ∧ ClauseRep2 (itemOfR (clauseRec2 s)) x :=
  fun s x t h => clauseRec2_ok s x t h

/-! ## The whole source word -/

def mL2 (x : Word) : Word := recordLoop clauseRec2 (pairWith (pairWith mN mS2) mCU x)

/-- **The registered source clauses**, as an encoded list of clause words. -/
def srcClausesW (x : Word) : Word := revListW (secondWord (secondWord (mL2 x)))

theorem mL2_polyTime : PolyTime mL2 :=
  polyTime_comp (g:=recordLoop clauseRec2)
    (recordLoop_polyTime clauseRec2 clauseRec2_polyTime 13 4 clauseRec2_length clauseRec2_suffix)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ mN_polyTime mS2_polyTime) mCU_polyTime)

theorem srcClausesW_polyTime : PolyTime srcClausesW :=
  polyTime_comp (g:=revListW) revListW_polyTime
    (polyTime_comp (g:=fun v => secondWord (secondWord v)) (secondWord_polyTime.comp secondWord_polyTime)
      mL2_polyTime)

theorem mL2_eq (x : Word) : mL2 x=iter (loopStep clauseRec2) (min (value (mCnt x)) (mS2 x).length)
    (pairWords [true] (pairWords (pairWords (mN x) (mS2 x)) [])) := by
  rw [mL2,pairWith,pairWith,recordLoop_eq,mCU,pairWith,capWord_spec,unary_length]

/-- On a valid word: `mN x = unary n` and the registered clause list. -/
theorem srcClausesW_main (x : Word) (src : BinarySource.Source) (h : BinarySource.parse x=some src) :
    mN x=unary src.variables ∧
      ∃cws, srcClausesW x=encodeList cws ∧ ListRel ClauseRep2 cws src.clauses := by
  unfold BinarySource.parse at h
  split at h
  next hm =>
    obtain ⟨⟨n,s1⟩,hn,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨cnt,s2⟩,hc,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    next hb =>
      obtain ⟨⟨cls,tl⟩,hf,h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      next he =>
        cases Option.some.inj h
        subst he
        obtain ⟨m,s',hit,hpu⟩ := uLoop (x.drop 32) 0 (x.drop 32).length (Nat.le_refl _)
        rw [hn] at hpu
        have hs' : s'=false::s1 ∧ m=n := by
          cases s' with
          | nil => simp [uOut] at hpu
          | cons b t =>
            cases b with
            | true => simp [uOut] at hpu
            | false =>
              simp only [uOut,Option.some.injEq,Prod.mk.injEq] at hpu
              rcases hpu with ⟨rfl,rfl⟩
              exact ⟨rfl,rfl⟩
        obtain ⟨hs1,hmn⟩ := hs'
        subst hs1
        rw [hmn] at hit
        have eUR : mUR x=pairWords (unary n) (false::s1) := by
          rw [mUR_eq,hit,Nat.zero_add]
        have eN : mN x=unary n := by simp [mN,eUR]
        have eS1 : mS1 x=s1 := by simp [mS1,eUR,RegisteredWordViews.tailWord]
        obtain ⟨_,v1,r1⟩ := gamma_ok s1 cnt s2 hc
        have eCnt : value (mCnt x)=cnt := by rw [mCnt,mG,eS1]; exact v1
        have eS2 : mS2 x=s2 := by rw [mS2,mG,eS1]; exact r1
        have hmin : min (value (mCnt x)) (mS2 x).length=cnt := by rw [eCnt,eS2]; omega
        obtain ⟨ws,hws,hiter⟩ := recordLoop_some clauseRec2 (liftCtx BinarySource.parseClause)
          ClauseRep2 clause_hok2 cnt (pairWords (unary n) s2) cls (pairWords (unary n) []) []
          (by rw [readMany_ctx,unary_length,hf]; rfl)
        have eL : mL2 x=pairWords [true] (pairWords (pairWords (unary n) [])
            (encodeList (ws.reverse++[]))) := by
          rw [mL2_eq,hmin,eN,eS2]; exact hiter
        refine ⟨eN,ws,?_,listRel_of_repList hws⟩
        simp [srcClausesW,eL,revListW_spec]
      next => simp at h
    next => simp at h
  next => simp at h

/-- The registered source clauses on valid words. -/
theorem srcClausesW_spec (x : Word) (src : BinarySource.Source) (h : BinarySource.parse x=some src) :
    ∃cws, srcClausesW x=encodeList cws ∧ ListRel ClauseRep2 cws src.clauses :=
  (srcClausesW_main x src h).2

theorem mN_spec (x : Word) (src : BinarySource.Source) (h : BinarySource.parse x=some src) :
    mN x=unary src.variables := (srcClausesW_main x src h).1

end ConvexUnfolding.SectionI.Reg3
