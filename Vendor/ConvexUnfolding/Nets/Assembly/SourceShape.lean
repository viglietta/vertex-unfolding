module

public import ConvexUnfolding.Machines.Verifier.HullStreams
public import ConvexUnfolding.Formula.CNSCounting

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered CNS source front end: validity bit and the number of owner doublets

One registered transducer pair on the
original CNS-v1 source word:

* `sourceTag x = [(BinarySource.parse x).isSome]` for **every** word `x`
  (`sourceTag_spec`), with `PolyTime sourceTag` (`sourceTag_polyTime`);
* `triplesW x`, a unary word, with `PolyTime triplesW` and, whenever
  `BinarySource.parse x = some src`,
  `(triplesW x).length = (BinarySource.compileSource src).triples`
  (`triplesW_length`): the number `r` of owner doublets of the unchanged
  compiled source, `r = 2*(n+m+4*aux+2)+1`.

The program follows the unchanged `BinarySource.parse` step by step (32-bit
magic, unary variable declaration, Elias-gamma clause count with its guard,
clause records with their literal records, empty tail). The variable count is
threaded as a context word through both record loops, so the literal index
guard `i < n` is checked exactly. Every loop has an all-input bound.

Proved here: the two statements above, unconditionally, for every input word.
-/

@[expose] public section
namespace ConvexUnfolding.SectionH.Reduction.SourceShape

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

abbrev W := Complexity.Word

/-! ### Generic registered helpers -/

/-- The bit `[|f w| ≤ |w|]`. -/
def fitW (f : W → W) : W → W :=
  combine (fun a _ => !a) (lessOf binOf (fun w => binOf (f w))) (lessOf binOf (fun w => binOf (f w)))

theorem fitW_spec (f : W → W) (w : W) : fitW f w=[decide ((f w).length≤w.length)] := by
  simp only [fitW,combine_spec,lessOf_spec,binOf_value,List.headD_cons]
  by_cases h : w.length<(f w).length
  · have h' : ¬(f w).length≤w.length := by omega
    simp [h,h']
  · have h' : (f w).length≤w.length := by omega
    simp [h,h']

theorem fitW_polyTime (f : W → W) (hf : PolyTime f) : PolyTime (fitW f) := by
  have h := lessOf_polyTime _ _ binOf_polyTime (polyTime_comp (g:=binOf) binOf_polyTime hf)
  exact combine_polyTime _ _ _ h h

/-- `f w` when it is no longer than `w`, otherwise the empty word. -/
def guardSuf (f : W → W) : W → W := condWord (fitW f) f (constWord [])

theorem guardSuf_length (f : W → W) (w : W) : (guardSuf f w).length≤w.length := by
  rw [guardSuf,condWord_spec,fitW_spec]
  by_cases h : (f w).length≤w.length <;> simp [h,constWord]

theorem guardSuf_fit (f : W → W) (w : W) (h : (f w).length≤w.length) : guardSuf f w=f w := by
  rw [guardSuf,condWord_spec,fitW_spec]; simp [h]

theorem guardSuf_polyTime (f : W → W) (hf : PolyTime f) : PolyTime (guardSuf f) :=
  condWord_polyTime _ _ _ (fitW_polyTime f hf) hf (constWord_polyTime _)

/-- Registered concatenation of two computed words. -/
def catW (f g : W → W) (w : W) : W := appendWord (pairWith f g w)

theorem catW_spec (f g : W → W) (w : W) : catW f g w=f w++g w := by
  simp [catW,pairWith]

theorem catW_polyTime (f g : W → W) (hf : PolyTime f) (hg : PolyTime g) : PolyTime (catW f g) :=
  polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime f g hf hg)

theorem iter_fix (f : W → W) (a : W) (h : f a=a) : ∀k, iter f k a=a := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ,h,ih]

/-! ### `readMany` helpers -/

theorem readMany_length {α : Type} (p : W → Option (α × W)) :
    ∀(k : Nat) (s : W) (xs : List α) (t : W), BinaryTarget.readMany p k s=some (xs,t) →
      xs.length=k := by
  intro k
  induction k with
  | zero =>
    intro s xs t h
    simp only [BinaryTarget.readMany,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  | succ k ih =>
    intro s xs t h
    cases hp : p s with
    | none => simp [BinaryTarget.readMany,hp] at h
    | some first =>
      rcases first with ⟨x,rest⟩
      cases hm : BinaryTarget.readMany p k rest with
      | none => simp [BinaryTarget.readMany,hp,hm] at h
      | some result =>
        rcases result with ⟨xs',t'⟩
        simp [BinaryTarget.readMany,hp,hm] at h
        rcases h with ⟨rfl,rfl⟩
        simp [ih rest xs' t' hm]

theorem readMany_suffix {α : Type} (p : W → Option (α × W))
    (hp : ∀s x t, p s=some (x,t) → t.length≤s.length) :
    ∀(k : Nat) (s : W) (xs : List α) (t : W), BinaryTarget.readMany p k s=some (xs,t) →
      t.length≤s.length := by
  intro k
  induction k with
  | zero =>
    intro s xs t h
    simp only [BinaryTarget.readMany,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact Nat.le_refl _
  | succ k ih =>
    intro s xs t h
    cases hq : p s with
    | none => simp [BinaryTarget.readMany,hq] at h
    | some first =>
      rcases first with ⟨x,rest⟩
      cases hm : BinaryTarget.readMany p k rest with
      | none => simp [BinaryTarget.readMany,hq,hm] at h
      | some result =>
        rcases result with ⟨xs',t'⟩
        simp [BinaryTarget.readMany,hq,hm] at h
        rcases h with ⟨rfl,rfl⟩
        exact Nat.le_trans (ih rest xs' t' hm) (hp s x rest hq)

/-- A parser with a numeric parameter, run on `pairWords context suffix`; the
parameter is the length of the context and the context is kept. -/
def liftCtx {α : Type} (q : Nat → W → Option (α × W)) (w : W) : Option (α × W) :=
  (q (firstWord w).length (secondWord w)).map (fun r => (r.1,pairWords (firstWord w) r.2))

theorem liftCtx_pair {α : Type} (q : Nat → W → Option (α × W)) (c s : W) :
    liftCtx q (pairWords c s)=(q c.length s).map (fun r => (r.1,pairWords c r.2)) := by
  simp [liftCtx]

theorem readMany_ctx {α : Type} (q : Nat → W → Option (α × W)) (c : W) :
    ∀(k : Nat) (s : W), BinaryTarget.readMany (liftCtx q) k (pairWords c s)=
      (BinaryTarget.readMany (q c.length) k s).map (fun r => (r.1,pairWords c r.2)) := by
  intro k
  induction k with
  | zero => intro s; simp [BinaryTarget.readMany]
  | succ k ih =>
    intro s
    cases hq : q c.length s with
    | none => simp [BinaryTarget.readMany,liftCtx_pair,hq]
    | some first =>
      rcases first with ⟨x,rest⟩
      have ih' := ih rest
      cases hm : BinaryTarget.readMany (q c.length) k rest with
      | none =>
        rw [hm] at ih'
        simp [BinaryTarget.readMany,liftCtx_pair,hq,hm,ih']
      | some result =>
        rcases result with ⟨xs,t⟩
        rw [hm] at ih'
        simp [BinaryTarget.readMany,liftCtx_pair,hq,hm,ih']

/-! ### The original literal and clause parsers, unpacked -/

theorem lit_some (n : Nat) (s : W) (l : Complexity.SAT.Literal) (t : W)
    (h : BinarySource.parseLiteral n s=some (l,t)) :
    ∃neg bits, s=neg::bits ∧ BinaryTarget.parseNat bits=some (l.var,t) ∧ l.var<n := by
  cases s with
  | nil => simp [BinarySource.parseLiteral] at h
  | cons neg bits =>
    cases hn : BinaryTarget.parseNat bits with
    | none => simp [BinarySource.parseLiteral,hn] at h
    | some p =>
      rcases p with ⟨i,tl⟩
      by_cases hi : i<n
      · simp [BinarySource.parseLiteral,hn,hi] at h
        rcases h with ⟨rfl,rfl⟩
        exact ⟨neg,bits,rfl,hn,hi⟩
      · simp [BinarySource.parseLiteral,hn,hi] at h

theorem lit_none (n : Nat) (s : W) (h : BinarySource.parseLiteral n s=none) :
    s=[] ∨ ∃neg bits, s=neg::bits ∧ (BinaryTarget.parseNat bits=none ∨
      ∃i t, BinaryTarget.parseNat bits=some (i,t) ∧ ¬i<n) := by
  cases s with
  | nil => exact Or.inl rfl
  | cons neg bits =>
    refine Or.inr ⟨neg,bits,rfl,?_⟩
    cases hn : BinaryTarget.parseNat bits with
    | none => exact Or.inl rfl
    | some p =>
      rcases p with ⟨i,tl⟩
      by_cases hi : i<n
      · simp [BinarySource.parseLiteral,hn,hi] at h
      · exact Or.inr ⟨i,tl,rfl,hi⟩

theorem lit_consumes (n : Nat) (s : W) (l : Complexity.SAT.Literal) (t : W)
    (h : BinarySource.parseLiteral n s=some (l,t)) : t.length≤s.length := by
  obtain ⟨neg,bits,rfl,hn,_⟩ := lit_some n s l t h
  have := BinaryTarget.parseNat_consumes bits l.var t hn
  simp only [List.length_cons]
  omega

theorem clause_some (n : Nat) (s : W) (cl : Complexity.SAT.Clause) (t : W)
    (h : BinarySource.parseClause n s=some (cl,t)) :
    ∃k rest, BinaryTarget.parseNat s=some (k,rest) ∧ k≤rest.length/2 ∧
      BinaryTarget.readMany (BinarySource.parseLiteral n) k rest=some (cl,t) := by
  unfold BinarySource.parseClause at h
  obtain ⟨⟨k,rest⟩,hk,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  next hb => exact ⟨k,rest,hk,hb,h⟩
  next => simp at h

theorem clause_none (n : Nat) (s : W) (h : BinarySource.parseClause n s=none) :
    BinaryTarget.parseNat s=none ∨ ∃k rest, BinaryTarget.parseNat s=some (k,rest) ∧
      (¬k≤rest.length/2 ∨
        (k≤rest.length/2 ∧ BinaryTarget.readMany (BinarySource.parseLiteral n) k rest=none)) := by
  cases hk : BinaryTarget.parseNat s with
  | none => exact Or.inl rfl
  | some p =>
    rcases p with ⟨k,rest⟩
    refine Or.inr ⟨k,rest,rfl,?_⟩
    by_cases hb : k≤rest.length/2
    · cases hr : BinaryTarget.readMany (BinarySource.parseLiteral n) k rest with
      | none => exact Or.inr ⟨hb,rfl⟩
      | some r =>
        exfalso
        have : BinarySource.parseClause n s=some r := by
          simp [BinarySource.parseClause,hk,hb,hr]
        rw [h] at this
        simp at this
    · exact Or.inl hb

/-! ### Literal records (context = unary variable count) -/

def lG (w : W) : W := BinaryGamma.wordFunction (RegisteredWordViews.tailWord (secondWord w))
def lSuf (w : W) : W := pairWords (firstWord w) (gRest (lG w))

def litTag : W → W :=
  combine (· && ·) (fun w => nonemptyWord (secondWord w))
    (combine (· && ·) (fun w => gTag (lG w))
      (combine (· && ·) (lessOf (fun w => gVal (lG w)) (fun w => binOf (firstWord w))) (fitW lSuf)))

/-- Record format `pairWords [tag] (pairWords item suffix)`; the item is empty. -/
def litRec : W → W := pairWith litTag (pairWith (constWord []) (guardSuf lSuf))

theorem lG_polyTime : PolyTime lG :=
  polyTime_comp (g:=BinaryGamma.wordFunction) BinaryGamma.wordFunction_polyTime
    (polyTime_comp (g:=RegisteredWordViews.tailWord) RegisteredWordViews.tailWord_polyTime
      secondWord_polyTime)

theorem lSuf_polyTime : PolyTime lSuf :=
  pairWith_polyTime _ _ firstWord_polyTime (polyTime_comp (g:=gRest) gRest_polyTime lG_polyTime)

theorem litTag_polyTime : PolyTime litTag :=
  combine_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime secondWord_polyTime)
    (combine_polyTime _ _ _ (polyTime_comp (g:=gTag) gTag_polyTime lG_polyTime)
      (combine_polyTime _ _ _
        (lessOf_polyTime _ _ (polyTime_comp (g:=gVal) gVal_polyTime lG_polyTime)
          (polyTime_comp (g:=binOf) binOf_polyTime firstWord_polyTime))
        (fitW_polyTime _ lSuf_polyTime)))

theorem litRec_polyTime : PolyTime litRec :=
  pairWith_polyTime _ _ litTag_polyTime
    (pairWith_polyTime _ _ (constWord_polyTime _) (guardSuf_polyTime _ lSuf_polyTime))

theorem litTag_length (w : W) : (litTag w).length=1 := by simp [litTag,combine_spec]

theorem litRec_length (w : W) : (litRec w).length≤1*w.length+4 := by
  have h := guardSuf_length lSuf w
  simp only [litRec,pairWith,constWord,Complexity.pairWords_length,litTag_length,List.length_nil]
  omega

theorem litRec_suffix (w : W) : (suffixOfR (litRec w)).length≤w.length := by
  simpa [suffixOfR,litRec,pairWith] using guardSuf_length lSuf w

theorem litRec_ok (w : W) (l : Complexity.SAT.Literal) (t : W)
    (h : liftCtx BinarySource.parseLiteral w=some (l,t)) :
    tagOfR (litRec w)=[true] ∧ suffixOfR (litRec w)=t ∧ True := by
  cases hq : BinarySource.parseLiteral (firstWord w).length (secondWord w) with
  | none => simp [liftCtx,hq] at h
  | some r =>
    rcases r with ⟨l',t0⟩
    simp only [liftCtx,hq,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    obtain ⟨neg,bits,hs,hn,hlt⟩ := lit_some _ _ l' t0 hq
    obtain ⟨t1,v1,r1⟩ := gamma_ok bits l'.var t0 hn
    have eG : lG w=BinaryGamma.wordFunction bits := by
      simp [lG,RegisteredWordViews.tailWord,hs]
    have eSuf : lSuf w=pairWords (firstWord w) t0 := by rw [lSuf,eG,r1]
    have hc := BinaryTarget.parseNat_consumes bits l'.var t0 hn
    have hr := repair_length w
    rw [hs] at hr
    have hfit : (lSuf w).length≤w.length := by
      rw [eSuf]
      simp only [Complexity.pairWords_length,List.length_cons] at hr ⊢
      omega
    refine ⟨?_,?_,trivial⟩
    · simp only [tagOfR,litRec,pairWith,firstWord_pair,litTag,combine_spec,nonemptyWord_spec,
        lessOf_spec,fitW_spec,binOf_value,eG,t1,v1,hs]
      simp [hfit,hlt]
    · simp only [suffixOfR,litRec,pairWith,secondWord_pair]
      rw [guardSuf_fit _ _ hfit,eSuf]

theorem litRec_fail (w : W) (h : liftCtx BinarySource.parseLiteral w=none) :
    (tagOfR (litRec w)).headD false=false := by
  have hq : BinarySource.parseLiteral (firstWord w).length (secondWord w)=none := by
    cases hq : BinarySource.parseLiteral (firstWord w).length (secondWord w) with
    | none => rfl
    | some r => simp [liftCtx,hq] at h
  simp only [tagOfR,litRec,pairWith,firstWord_pair,litTag,combine_spec,List.headD_cons]
  rcases lit_none _ _ hq with hs|⟨neg,bits,hs,hb|⟨i,t,hn,hi⟩⟩
  · simp [nonemptyWord_spec,hs]
  · have eG : lG w=BinaryGamma.wordFunction bits := by
      simp [lG,RegisteredWordViews.tailWord,hs]
    simp [eG,gamma_fail _ hb]
  · have eG : lG w=BinaryGamma.wordFunction bits := by
      simp [lG,RegisteredWordViews.tailWord,hs]
    obtain ⟨_,v1,_⟩ := gamma_ok bits i t hn
    simp [lessOf_spec,binOf_value,eG,v1,hi]

/-! ### Clause records -/

def twoW : W := [false,true]
theorem twoW_value : value twoW=2 := rfl

def cG (w : W) : W := BinaryGamma.wordFunction (secondWord w)
def cK (w : W) : W := gVal (cG w)
def cR (w : W) : W := gRest (cG w)
def cU (w : W) : W := capWord (pairWith cK cR w)
def cL (w : W) : W := recordLoop litRec (pairWith (pairWith firstWord cR) cU w)
def cSuf (w : W) : W := firstWord (secondWord (cL w))

def clauseTag : W → W :=
  combine (· && ·) (fun w => gTag (cG w))
    (combine (· && ·) (countOk twoW cK cR) (combine (· && ·) (fun w => firstWord (cL w)) (fitW cSuf)))

def clauseItem (w : W) : W := RegisteredWordViews.tailWord (cU w)

/-- Clause record; the item is `unary (k-1)` for a clause of `k` literals. -/
def clauseRec : W → W := pairWith clauseTag (pairWith clauseItem (guardSuf cSuf))

theorem cG_polyTime : PolyTime cG :=
  polyTime_comp (g:=BinaryGamma.wordFunction) BinaryGamma.wordFunction_polyTime secondWord_polyTime
theorem cK_polyTime : PolyTime cK := polyTime_comp (g:=gVal) gVal_polyTime cG_polyTime
theorem cR_polyTime : PolyTime cR := polyTime_comp (g:=gRest) gRest_polyTime cG_polyTime
theorem cU_polyTime : PolyTime cU :=
  polyTime_comp (g:=capWord) capWord_polyTime (pairWith_polyTime _ _ cK_polyTime cR_polyTime)
theorem cL_polyTime : PolyTime cL :=
  polyTime_comp (g:=recordLoop litRec)
    (recordLoop_polyTime litRec litRec_polyTime 1 4 litRec_length litRec_suffix)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ firstWord_polyTime cR_polyTime) cU_polyTime)
theorem cSuf_polyTime : PolyTime cSuf :=
  polyTime_comp (g:=fun v => firstWord (secondWord v)) (firstWord_polyTime.comp secondWord_polyTime)
    cL_polyTime

theorem clauseTag_polyTime : PolyTime clauseTag :=
  combine_polyTime _ _ _ (polyTime_comp (g:=gTag) gTag_polyTime cG_polyTime)
    (combine_polyTime _ _ _ (countOk_polyTime _ _ _ cK_polyTime cR_polyTime)
      (combine_polyTime _ _ _ (polyTime_comp (g:=firstWord) firstWord_polyTime cL_polyTime)
        (fitW_polyTime _ cSuf_polyTime)))

theorem clauseRec_polyTime : PolyTime clauseRec :=
  pairWith_polyTime _ _ clauseTag_polyTime
    (pairWith_polyTime _ _
      (polyTime_comp (g:=RegisteredWordViews.tailWord) RegisteredWordViews.tailWord_polyTime cU_polyTime)
      (guardSuf_polyTime _ cSuf_polyTime))

theorem cU_eq (w : W) : cU w=unary (min (value (cK w)) (cR w).length) := by
  rw [cU,pairWith,capWord_spec]

theorem cR_length (w : W) : (cR w).length≤w.length :=
  Nat.le_trans (gamma_length (secondWord w)).2 (secondWord_length_le w)

theorem clauseItem_length (w : W) : (clauseItem w).length≤w.length := by
  have h1 := cR_length w
  have h2 : (cU w).length≤(cR w).length := by rw [cU_eq,unary_length]; omega
  have h3 : (clauseItem w).length≤(cU w).length := by
    simp [clauseItem,RegisteredWordViews.tailWord]
  omega

theorem clauseTag_length (w : W) : (clauseTag w).length=1 := by simp [clauseTag,combine_spec]

theorem clauseRec_length (w : W) : (clauseRec w).length≤3*w.length+4 := by
  have h1 := guardSuf_length cSuf w
  have h2 := clauseItem_length w
  simp only [clauseRec,pairWith,Complexity.pairWords_length,clauseTag_length]
  omega

theorem clauseRec_suffix (w : W) : (suffixOfR (clauseRec w)).length≤w.length := by
  simpa [suffixOfR,clauseRec,pairWith] using guardSuf_length cSuf w

theorem cL_eq (w : W) : cL w=iter (loopStep litRec) (min (value (cK w)) (cR w).length)
    (pairWords [true] (pairWords (pairWords (firstWord w) (cR w)) [])) := by
  rw [cL,pairWith,pairWith,recordLoop_eq,cU_eq,unary_length]

theorem lit_hok : ∀s x t, liftCtx BinarySource.parseLiteral s=some (x,t) →
    tagOfR (litRec s)=[true] ∧ suffixOfR (litRec s)=t ∧ (fun (_ : W) (_ : Complexity.SAT.Literal) => True)
      (itemOfR (litRec s)) x :=
  fun s x t h => litRec_ok s x t h

theorem clauseRec_ok (w : W) (cl : Complexity.SAT.Clause) (t : W)
    (h : liftCtx BinarySource.parseClause w=some (cl,t)) :
    tagOfR (clauseRec w)=[true] ∧ suffixOfR (clauseRec w)=t ∧
      itemOfR (clauseRec w)=unary (cl.length-1) := by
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
    obtain ⟨ws,_,hit⟩ := recordLoop_some litRec (liftCtx BinarySource.parseLiteral)
      (fun (_ : W) (_ : Complexity.SAT.Literal) => True) lit_hok k
      (pairWords (firstWord w) rest) cl' (pairWords (firstWord w) t0) []
      (by rw [readMany_ctx,hr]; rfl)
    have eL : cL w=pairWords [true] (pairWords (pairWords (firstWord w) t0) (encodeList (ws.reverse++[]))) := by
      rw [cL_eq,hmin,eR]; exact hit
    have eSuf : cSuf w=pairWords (firstWord w) t0 := by simp [cSuf,eL]
    have hlen := readMany_length _ k rest cl' t0 hr
    have hsuf := readMany_suffix _ (lit_consumes ((firstWord w).length)) k rest cl' t0 hr
    have hc := BinaryTarget.parseNat_consumes (secondWord w) k rest hk
    have hrep := repair_length w
    have hfit : (cSuf w).length≤w.length := by
      rw [eSuf]
      simp only [Complexity.pairWords_length] at hrep ⊢
      omega
    refine ⟨?_,?_,?_⟩
    · simp only [tagOfR,clauseRec,pairWith,firstWord_pair,clauseTag,combine_spec,countOk_spec,
        fitW_spec,eT,eK,eR,twoW_value,eL]
      simp [h2,hfit]
    · simp only [suffixOfR,clauseRec,pairWith,secondWord_pair]
      rw [guardSuf_fit _ _ hfit,eSuf]
    · simp only [itemOfR,clauseRec,pairWith,secondWord_pair,firstWord_pair,clauseItem]
      rw [cU_eq,hmin,hlen]
      simp [unary,RegisteredWordViews.tailWord,List.tail_replicate]

theorem clauseRec_fail (w : W) (h : liftCtx BinarySource.parseClause w=none) :
    (tagOfR (clauseRec w)).headD false=false := by
  have hq : BinarySource.parseClause (firstWord w).length (secondWord w)=none := by
    cases hq : BinarySource.parseClause (firstWord w).length (secondWord w) with
    | none => rfl
    | some r => simp [liftCtx,hq] at h
  simp only [tagOfR,clauseRec,pairWith,firstWord_pair,clauseTag,combine_spec,List.headD_cons]
  rcases clause_none _ _ hq with hn|⟨k,rest,hk,hb|⟨hb,hr⟩⟩
  · have eT : gTag (cG w)=[false] := gamma_fail _ hn
    simp [eT]
  · obtain ⟨_,v1,r1⟩ := gamma_ok (secondWord w) k rest hk
    have eK : value (cK w)=k := v1
    have eR : cR w=rest := r1
    have : ¬k*2≤rest.length := fun hh => hb (count_le' (by decide) hh)
    simp [countOk_spec,eK,eR,twoW_value,this]
  · obtain ⟨_,v1,r1⟩ := gamma_ok (secondWord w) k rest hk
    have eK : value (cK w)=k := v1
    have eR : cR w=rest := r1
    have h2 : k*2≤rest.length := count_le (by decide) hb
    have hmin : min (value (cK w)) (cR w).length=k := by rw [eK,eR]; omega
    have hok : (firstWord (cL w)).headD false=false := by
      rw [cL_eq,hmin,eR]
      exact recordLoop_none litRec (liftCtx BinarySource.parseLiteral)
        (fun s x t hp => ⟨(litRec_ok s x t hp).1,(litRec_ok s x t hp).2.1⟩)
        litRec_fail k (pairWords (firstWord w) rest) []
        (by rw [readMany_ctx,hr]; rfl)
    simp only [hok,Bool.false_and,Bool.and_false]

theorem clause_hok : ∀s x t, liftCtx BinarySource.parseClause s=some (x,t) →
    tagOfR (clauseRec s)=[true] ∧ suffixOfR (clauseRec s)=t ∧
      (fun (item : W) (c : Complexity.SAT.Clause) => item=unary (c.length-1)) (itemOfR (clauseRec s)) x :=
  fun s x t h => clauseRec_ok s x t h

/-! ### The unary variable declaration -/

def uStep : W → W :=
  condWord (fun a => headIs true (secondWord a))
    (pairWith (catW firstWord (constWord [true])) (fun a => RegisteredWordViews.tailWord (secondWord a)))
    (fun a => a)

theorem uStep_polyTime : PolyTime uStep :=
  condWord_polyTime _ _ _ (polyTime_comp (g:=headIs true) (headIs_polyTime true) secondWord_polyTime)
    (pairWith_polyTime _ _ (catW_polyTime _ _ firstWord_polyTime (constWord_polyTime _))
      (polyTime_comp (g:=RegisteredWordViews.tailWord) RegisteredWordViews.tailWord_polyTime
        secondWord_polyTime))
    polyTime_id

theorem uStep_length (a : W) : (uStep a).length≤a.length+3 := by
  have hr := repair_length a
  rw [uStep,condWord_spec]
  split
  · simp only [pairWith,catW_spec,constWord,Complexity.pairWords_length,List.length_append,
      List.length_cons,List.length_nil,RegisteredWordViews.tailWord,List.length_tail] at hr ⊢
    omega
  · omega

theorem uStep_true (u t : W) : uStep (pairWords u (true::t))=pairWords (u++[true]) t := by
  simp [uStep,condWord_spec,headIs_spec,pairWith,catW_spec,constWord,RegisteredWordViews.tailWord]

theorem uStep_stop (u s : W) (h : s.head?≠some true) : uStep (pairWords u s)=pairWords u s := by
  simp [uStep,condWord_spec,headIs_spec,h]

/-- Outcome of the unary parse from the stopping suffix. -/
def uOut (m : Nat) : W → Option (Nat × W)
  | false::t => some (m,t)
  | _ => none

theorem uOut_succ (m : Nat) (s : W) :
    (uOut m s).map (fun p => (p.1+1,p.2))=uOut (m+1) s := by
  cases s with
  | nil => rfl
  | cons b t => cases b <;> rfl

theorem uLoop : ∀(s : W) (j k : Nat), s.length≤k →
    ∃m s', iter uStep k (pairWords (unary j) s)=pairWords (unary (j+m)) s' ∧
      BinarySource.parseUnary s=uOut m s' := by
  intro s
  induction s with
  | nil =>
    intro j k _
    refine ⟨0,[],?_,?_⟩
    · rw [iter_fix _ _ (uStep_stop _ _ (by simp))]
      rfl
    · simp [BinarySource.parseUnary,uOut]
  | cons b t ih =>
    intro j k hk
    cases b with
    | false =>
      refine ⟨0,false::t,?_,?_⟩
      · rw [iter_fix _ _ (uStep_stop _ _ (by simp))]
        rfl
      · simp [BinarySource.parseUnary,uOut]
    | true =>
      obtain ⟨k',rfl⟩ : ∃k', k=k'+1 := ⟨k-1,by simp at hk; omega⟩
      have hk' : t.length≤k' := by simp at hk; omega
      obtain ⟨m,s',h1,h2⟩ := ih (j+1) k' hk'
      refine ⟨m+1,s',?_,?_⟩
      · rw [iter_succ,uStep_true,unary_succ,h1,show j+1+m=j+(m+1) by omega]
      · rw [← uOut_succ,← h2]
        simp [BinarySource.parseUnary]

/-! ### The whole source word -/

def oneW : W := [true]
theorem oneW_value : value oneW=1 := rfl

def mS0 : W → W := dropBits 32
def mUR (x : W) : W := iterateWord uStep (pairWith (pairWith (constWord []) mS0) mS0 x)
def mTagU (x : W) : W := headIs false (secondWord (mUR x))
def mN (x : W) : W := firstWord (mUR x)
def mS1 (x : W) : W := RegisteredWordViews.tailWord (secondWord (mUR x))
def mG (x : W) : W := BinaryGamma.wordFunction (mS1 x)
def mCnt (x : W) : W := gVal (mG x)
def mS2 (x : W) : W := gRest (mG x)
def mCU (x : W) : W := capWord (pairWith mCnt mS2 x)
def mL (x : W) : W := recordLoop clauseRec (pairWith (pairWith mN mS2) mCU x)
def mOk (x : W) : W := firstWord (mL x)
def mSuf (x : W) : W := firstWord (secondWord (mL x))
def mAcc (x : W) : W := secondWord (secondWord (mL x))
def mEnd : W → W :=
  combine (fun a _ => !a) (fun x => nonemptyWord (secondWord (mSuf x)))
    (fun x => nonemptyWord (secondWord (mSuf x)))

/-- The validity bit of the CNS source word. -/
def sourceTag : W → W :=
  combine (· && ·) (prefixW BinarySource.magic)
    (combine (· && ·) mTagU
      (combine (· && ·) (fun x => gTag (mG x))
        (combine (· && ·) (countOk oneW mCnt mS2) (combine (· && ·) mOk mEnd))))

/-- Concatenation of the clause items: `unary (auxiliaryCount clauses)`. -/
def mAux (x : W) : W := foldWord appendWord (pairWith (constWord []) mAcc x)

def mBase : W → W :=
  catW mN (catW mCU (catW mAux (catW mAux (catW mAux (catW mAux (constWord [true,true]))))))

/-- Unary number of owner doublets `r = 2*(n+m+4*aux+2)+1`. -/
def triplesW : W → W := catW mBase (catW mBase (constWord [true]))

theorem mUR_polyTime : PolyTime mUR :=
  polyTime_comp (g:=iterateWord uStep)
    (iterateWord_polyTime_of_additive uStep uStep_polyTime 3 uStep_length)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ (constWord_polyTime _) (dropBits_polyTime 32))
      (dropBits_polyTime 32))
theorem mTagU_polyTime : PolyTime mTagU :=
  polyTime_comp (g:=fun v => headIs false (secondWord v))
    (polyTime_comp (g:=headIs false) (headIs_polyTime false) secondWord_polyTime) mUR_polyTime
theorem mN_polyTime : PolyTime mN := polyTime_comp (g:=firstWord) firstWord_polyTime mUR_polyTime
theorem mS1_polyTime : PolyTime mS1 :=
  polyTime_comp (g:=fun v => RegisteredWordViews.tailWord (secondWord v))
    (polyTime_comp (g:=RegisteredWordViews.tailWord) RegisteredWordViews.tailWord_polyTime
      secondWord_polyTime) mUR_polyTime
theorem mG_polyTime : PolyTime mG :=
  polyTime_comp (g:=BinaryGamma.wordFunction) BinaryGamma.wordFunction_polyTime mS1_polyTime
theorem mCnt_polyTime : PolyTime mCnt := polyTime_comp (g:=gVal) gVal_polyTime mG_polyTime
theorem mS2_polyTime : PolyTime mS2 := polyTime_comp (g:=gRest) gRest_polyTime mG_polyTime
theorem mCU_polyTime : PolyTime mCU :=
  polyTime_comp (g:=capWord) capWord_polyTime (pairWith_polyTime _ _ mCnt_polyTime mS2_polyTime)
theorem mL_polyTime : PolyTime mL :=
  polyTime_comp (g:=recordLoop clauseRec)
    (recordLoop_polyTime clauseRec clauseRec_polyTime 3 4 clauseRec_length clauseRec_suffix)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ mN_polyTime mS2_polyTime) mCU_polyTime)
theorem mOk_polyTime : PolyTime mOk := polyTime_comp (g:=firstWord) firstWord_polyTime mL_polyTime
theorem mSuf_polyTime : PolyTime mSuf :=
  polyTime_comp (g:=fun v => firstWord (secondWord v)) (firstWord_polyTime.comp secondWord_polyTime)
    mL_polyTime
theorem mAcc_polyTime : PolyTime mAcc :=
  polyTime_comp (g:=fun v => secondWord (secondWord v)) (secondWord_polyTime.comp secondWord_polyTime)
    mL_polyTime
theorem mEnd_polyTime : PolyTime mEnd := by
  have h : PolyTime (fun x => nonemptyWord (secondWord (mSuf x))) :=
    polyTime_comp (g:=fun v => nonemptyWord (secondWord v))
      (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime secondWord_polyTime) mSuf_polyTime
  exact combine_polyTime _ _ _ h h

theorem sourceTag_polyTime : PolyTime sourceTag :=
  combine_polyTime _ _ _ (prefixW_polyTime _)
    (combine_polyTime _ _ _ mTagU_polyTime
      (combine_polyTime _ _ _ (polyTime_comp (g:=gTag) gTag_polyTime mG_polyTime)
        (combine_polyTime _ _ _ (countOk_polyTime _ _ _ mCnt_polyTime mS2_polyTime)
          (combine_polyTime _ _ _ mOk_polyTime mEnd_polyTime))))

theorem mAux_polyTime : PolyTime mAux :=
  polyTime_comp (g:=foldWord appendWord)
    (foldWord_polyTime appendWord appendWord_polyTime 1 0 (fun acc x => by simp))
    (pairWith_polyTime _ _ (constWord_polyTime _) mAcc_polyTime)

theorem mBase_polyTime : PolyTime mBase :=
  catW_polyTime _ _ mN_polyTime (catW_polyTime _ _ mCU_polyTime
    (catW_polyTime _ _ mAux_polyTime (catW_polyTime _ _ mAux_polyTime
      (catW_polyTime _ _ mAux_polyTime (catW_polyTime _ _ mAux_polyTime (constWord_polyTime _))))))

theorem triplesW_polyTime : PolyTime triplesW :=
  catW_polyTime _ _ mBase_polyTime (catW_polyTime _ _ mBase_polyTime (constWord_polyTime _))

/-! ### Stage equations -/

theorem mUR_eq (x : W) : mUR x=iter uStep (x.drop 32).length (pairWords (unary 0) (x.drop 32)) := by
  simp only [mUR,pairWith,constWord,iterateWord_pair,mS0,dropBits_spec]
  rfl

theorem mL_eq (x : W) : mL x=iter (loopStep clauseRec) (min (value (mCnt x)) (mS2 x).length)
    (pairWords [true] (pairWords (pairWords (mN x) (mS2 x)) [])) := by
  rw [mL,pairWith,pairWith,recordLoop_eq,mCU,pairWith,capWord_spec,unary_length]

theorem mEnd_eq (x : W) : mEnd x=[decide (secondWord (mSuf x)=[])] := by
  rw [mEnd,combine_spec,nonemptyWord_spec]
  by_cases h : secondWord (mSuf x)=[] <;> simp [h]

theorem foldl_append_length (xs : List W) (acc : W) :
    (xs.foldl (fun a v => appendWord (pairWords a v)) acc).length=acc.length+(xs.map List.length).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons v xs ih =>
    rw [List.foldl_cons,ih]
    simp
    omega

theorem repList_aux_sum {ws : List W} {cls : List Complexity.SAT.Clause}
    (h : RepList (fun (item : W) (c : Complexity.SAT.Clause) => item=unary (c.length-1)) ws cls) :
    (ws.map List.length).sum=CountingCNF.auxiliaryCount cls := by
  induction h with
  | nil => rfl
  | @cons w ws c cs hw _ ih =>
    have he : CountingCNF.auxiliaryCount (c::cs)=CountingCNF.clauseAux c+CountingCNF.auxiliaryCount cs := rfl
    have hc : CountingCNF.clauseAux c=c.length-1 := rfl
    rw [he,hc,← ih,hw]
    simp

/-! ### Meaning on successful parses -/

theorem main_some (x : W) (src : BinarySource.Source) (h : BinarySource.parse x=some src) :
    sourceTag x=[true] ∧ (triplesW x).length=(BinarySource.compileSource src).triples := by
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
        -- unary declaration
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
        have eTU : mTagU x=[true] := by
          simp [mTagU,eUR,headIs_spec]
        have eN : mN x=unary n := by simp [mN,eUR]
        have eS1 : mS1 x=s1 := by simp [mS1,eUR,RegisteredWordViews.tailWord]
        -- clause count
        obtain ⟨t1,v1,r1⟩ := gamma_ok s1 cnt s2 hc
        have eT : gTag (mG x)=[true] := by rw [mG,eS1]; exact t1
        have eCnt : value (mCnt x)=cnt := by rw [mCnt,mG,eS1]; exact v1
        have eS2 : mS2 x=s2 := by rw [mS2,mG,eS1]; exact r1
        have eC : countOk oneW mCnt mS2 x=[true] := by
          rw [countOk_spec,eCnt,eS2,oneW_value]; simp [hb]
        have hmin : min (value (mCnt x)) (mS2 x).length=cnt := by rw [eCnt,eS2]; omega
        -- clause loop
        obtain ⟨ws,hws,hiter⟩ := recordLoop_some clauseRec (liftCtx BinarySource.parseClause)
          (fun (item : W) (c : Complexity.SAT.Clause) => item=unary (c.length-1)) clause_hok cnt
          (pairWords (unary n) s2) cls (pairWords (unary n) []) []
          (by rw [readMany_ctx,unary_length,hf]; rfl)
        have eL : mL x=pairWords [true] (pairWords (pairWords (unary n) []) (encodeList (ws.reverse++[]))) := by
          rw [mL_eq,hmin,eN,eS2]; exact hiter
        have eOk : mOk x=[true] := by simp [mOk,eL]
        have eSuf : mSuf x=pairWords (unary n) [] := by simp [mSuf,eL]
        have eAcc : mAcc x=encodeList ws.reverse := by simp [mAcc,eL]
        have eE : mEnd x=[true] := by rw [mEnd_eq,eSuf]; simp
        have eM : prefixW BinarySource.magic x=[true] := by
          rw [prefixW_spec,BinarySource.magic_length]; simp [hm]
        refine ⟨?_,?_⟩
        · simp only [sourceTag,combine_spec,eM,eTU,eT,eC,eOk,eE,List.headD_cons,Bool.and_self]
        · have eAux : (mAux x).length=CountingCNF.auxiliaryCount cls := by
            simp only [mAux,pairWith,constWord,eAcc,foldWord_spec]
            rw [foldl_append_length,List.map_reverse,List.sum_reverse,repList_aux_sum hws]
            simp
          have eCU : (mCU x).length=cnt := by
            rw [mCU,pairWith,capWord_spec,unary_length,hmin]
          have hlen := readMany_length _ cnt s2 cls [] hf
          have hB : (BinarySource.compileSource ⟨n,cls⟩).triples=
              (CountingCNF.balancedWeights n cls).length := rfl
          rw [hB,CountingCNF.balancedWeights_length]
          simp only [triplesW,mBase,catW_spec,constWord,List.length_append,eN,unary_length,eCU,eAux,
            List.length_cons,List.length_nil]
          rw [hlen]
          omega
      next => simp at h
    next => simp at h
  next => simp at h

/-! ### Meaning on failed parses -/

theorem main_none (x : W) (h : BinarySource.parse x=none) : sourceTag x=[false] := by
  by_cases hm : x.take 32=BinarySource.magic
  case neg =>
    have eM : prefixW BinarySource.magic x=[false] := by
      rw [prefixW_spec,BinarySource.magic_length]; simp [hm]
    simp [sourceTag,combine_spec,eM]
  obtain ⟨m,s',hit,hpu⟩ := uLoop (x.drop 32) 0 (x.drop 32).length (Nat.le_refl _)
  have eUR : mUR x=pairWords (unary m) s' := by rw [mUR_eq,hit,Nat.zero_add]
  cases hn : BinarySource.parseUnary (x.drop 32) with
  | none =>
    rw [hn] at hpu
    have eTU : mTagU x=[false] := by
      simp only [mTagU,eUR,secondWord_pair,headIs_spec]
      cases s' with
      | nil => simp
      | cons b t =>
        cases b with
        | false => simp [uOut] at hpu
        | true => simp
    simp [sourceTag,combine_spec,eTU]
  | some p1 =>
  rcases p1 with ⟨n,s1⟩
  rw [hn] at hpu
  have hs' : s'=false::s1 := by
    cases s' with
    | nil => simp [uOut] at hpu
    | cons b t =>
      cases b with
      | true => simp [uOut] at hpu
      | false =>
        simp only [uOut,Option.some.injEq,Prod.mk.injEq] at hpu
        rcases hpu with ⟨rfl,rfl⟩
        rfl
  subst hs'
  have eN : mN x=unary m := by simp [mN,eUR]
  have eS1 : mS1 x=s1 := by simp [mS1,eUR,RegisteredWordViews.tailWord]
  have hmn : m=n := by
    simp only [uOut,Option.some.injEq,Prod.mk.injEq] at hpu
    exact hpu.1.symm
  rw [hmn] at eN
  cases hc : BinaryTarget.parseNat s1 with
  | none =>
    have eT : gTag (mG x)=[false] := by rw [mG,eS1]; exact gamma_fail _ hc
    simp [sourceTag,combine_spec,eT]
  | some p2 =>
  rcases p2 with ⟨cnt,s2⟩
  obtain ⟨_,v1,r1⟩ := gamma_ok s1 cnt s2 hc
  have eCnt : value (mCnt x)=cnt := by rw [mCnt,mG,eS1]; exact v1
  have eS2 : mS2 x=s2 := by rw [mS2,mG,eS1]; exact r1
  by_cases hb : cnt≤s2.length
  case neg =>
    have eC : countOk oneW mCnt mS2 x=[false] := by
      rw [countOk_spec,eCnt,eS2,oneW_value]; simp [hb]
    simp [sourceTag,combine_spec,eC]
  have hmin : min (value (mCnt x)) (mS2 x).length=cnt := by rw [eCnt,eS2]; omega
  cases hf : BinaryTarget.readMany (BinarySource.parseClause n) cnt s2 with
  | none =>
    have eOk : (mOk x).headD false=false := by
      rw [mOk,mL_eq,hmin,eN,eS2]
      exact recordLoop_none clauseRec (liftCtx BinarySource.parseClause)
        (fun s x t hp => ⟨(clauseRec_ok s x t hp).1,(clauseRec_ok s x t hp).2.1⟩)
        clauseRec_fail cnt (pairWords (unary n) s2) []
        (by rw [readMany_ctx,unary_length,hf]; rfl)
    simp only [sourceTag,combine_spec,eOk,List.headD_cons,Bool.and_false,Bool.false_and]
  | some p3 =>
  rcases p3 with ⟨cls,tl⟩
  obtain ⟨ws,_,hiter⟩ := recordLoop_some clauseRec (liftCtx BinarySource.parseClause)
    (fun (item : W) (c : Complexity.SAT.Clause) => item=unary (c.length-1)) clause_hok cnt
    (pairWords (unary n) s2) cls (pairWords (unary n) tl) []
    (by rw [readMany_ctx,unary_length,hf]; rfl)
  have eL : mL x=pairWords [true] (pairWords (pairWords (unary n) tl) (encodeList (ws.reverse++[]))) := by
    rw [mL_eq,hmin,eN,eS2]; exact hiter
  have eSuf : mSuf x=pairWords (unary n) tl := by simp [mSuf,eL]
  by_cases he : tl=[]
  · exfalso
    have : BinarySource.parse x=some ⟨n,cls⟩ := by
      simp [BinarySource.parse,hm,hn,hc,hb,hf,he]
    rw [h] at this
    simp at this
  · have eE : mEnd x=[false] := by rw [mEnd_eq,eSuf]; simp [he]
    simp [sourceTag,combine_spec,eE]

/-! ### Exported statements -/

/-- On every input word the validity bit is exactly the success of the
unchanged CNS parser. -/
theorem sourceTag_spec (x : W) : sourceTag x=[(BinarySource.parse x).isSome] := by
  cases h : BinarySource.parse x with
  | none => simpa using main_none x h
  | some src => simpa using (main_some x src h).1

/-- On a valid source word the unary output has length `r`, the number of
owner doublets of the unchanged compiled source. -/
theorem triplesW_length (x : W) (src : BinarySource.Source) (h : BinarySource.parse x=some src) :
    (triplesW x).length=(BinarySource.compileSource src).triples :=
  (main_some x src h).2

end ConvexUnfolding.SectionH.Reduction.SourceShape
