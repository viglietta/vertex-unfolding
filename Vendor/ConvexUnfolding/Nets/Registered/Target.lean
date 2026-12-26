module

public import ConvexUnfolding.Nets.Registered.SourceInterface
public import ConvexUnfolding.Nets.Assembly.SourceShape

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered padded target `T = srcT x`

Module `ConvexUnfolding.Nets.Registered.Target`.

The padded target of the unchanged compiler
(`BinarySource.compileSource`, i.e. `CountingSimplePadding.separatedTarget` over
`CountingCNF.balancedTarget = SATWeights.target (range V) (paddedCompile n f)`) depends only on
three counts of the source: `V = n + aux + 1` (target variables), `M = m + 3·aux + 1`
(clauses of `paddedCompile`) and `r = 2(V+M)+1` (balanced weights). By `SATWeights.target_eq`
and the definition of `paddedTarget`/`defaultRadix`,

`T = 8^M·ones8 V + 4·ones8 M + 4^(r+1)·ones4 r`,

and the three summands occupy disjoint bit ranges, so the little-endian binary word of `T` is

`[0,0,1]^M ++ [1,0,0]^V ++ [0]^(V+M+4) ++ [1,0]^r`.

`targetW` writes this word from the unary counts that the registered front end
`SourceShape` already computes (`mN = 1^n`, `mCU = 1^m`, `mAux = 1^aux` on valid words).

Proved (all `PolyTime` statements on every input word, no hypothesis):
* `blockW_spec`, `blockW_polyTime`: registered repetition of a fixed bit block;
* `shape_counts`: on a valid word, `|mN x| = n`, `|mCU x| = m`, `|mAux x| = aux`;
* `targetW_polyTime : PolyTime targetW`;
* **`targetW_spec : Reg.TargetSpec targetW`**;
* `ntW_spec : Reg.NTSpec ntW`, `ntW_polyTime` for `ntW := Reg.ntWOf targetW`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg3

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface (srcN srcT srcN_of_parse srcT_of_parse)
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionG.HullIndexing
open ConvexUnfolding.SectionG.HullScanTools
open ConvexUnfolding.SectionG.StreamTools
open ConvexUnfolding.SectionG.StreamRecords
open ConvexUnfolding.SectionG.HullStreams
open ConvexUnfolding.SectionH.Reduction.SourceShape

/-! ## Registered repetition of a fixed block -/

/-- `blockOf blk g x = blk ++ blk ++ … ` (`|g x|` copies). -/
def blockOf (blk : W) (g : W → W) : W → W :=
  iterateWith (catW (fun a => a) (constWord blk)) (constWord []) g

theorem iter_append (blk : W) : ∀(n : Nat) (a : W),
    iter (catW (fun a => a) (constWord blk)) n a=a++(List.replicate n blk).flatten := by
  intro n
  induction n with
  | zero => intro a; simp
  | succ n ih =>
    intro a
    rw [iter_succ,ih,catW_spec]
    simp [constWord,List.replicate_succ]

theorem blockOf_spec (blk : W) (g : W → W) (x : W) :
    blockOf blk g x=(List.replicate (g x).length blk).flatten := by
  simp [blockOf,iterateWith,constWord,iter_append]

theorem blockOf_polyTime (blk : W) (g : W → W) (hg : PolyTime g) : PolyTime (blockOf blk g) := by
  have hf : PolyTime (catW (fun a => a) (constWord blk)) :=
    catW_polyTime _ _ polyTime_id (constWord_polyTime blk)
  exact iterateWith_polyTime _ _ _
    (iterateWord_polyTime_of_additive _ hf blk.length (fun a => by
      rw [catW_spec]; simp [constWord]))
    (constWord_polyTime []) hg

theorem flatten_replicate_length (n : Nat) (blk : W) :
    ((List.replicate n blk).flatten).length=n*blk.length := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ,List.flatten_cons,List.length_append,ih]; grind

/-! ## Values of the repeated blocks -/

/-- `ones8 n = 1 + 8 + … + 8^(n-1)` (the base-8 all-one value of `SATWeights`). -/
def ones8 (n : Nat) : Nat := Radix.value 8 (List.replicate n 1)

theorem value_rep001 (n : Nat) : value ((List.replicate n [false,false,true]).flatten)=4*ones8 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.flatten_cons,ones8,Radix.value] at ih ⊢
    simp [value,bit,ih]
    omega

theorem value_rep100 (n : Nat) : value ((List.replicate n [true,false,false]).flatten)=ones8 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.flatten_cons,ones8,Radix.value] at ih ⊢
    simp [value,bit,ih]
    omega

theorem value_rep0 (n : Nat) : value ((List.replicate n [false]).flatten)=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.singleton_append,value,ih]
    rfl

theorem value_rep10 (n : Nat) :
    value ((List.replicate n [true,false]).flatten)=CountingSimplePadding.ones4 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CountingSimplePadding.ones4_succ]
    simp only [List.replicate_succ,List.flatten_cons] at ih ⊢
    simp [value,bit,ih]
    omega

/-! ## The three counts on a valid word -/

/-- On a valid source word the registered front end has computed the unary numbers
of declared variables, clauses and auxiliary gate outputs. -/
theorem shape_counts (x : W) (src : BinarySource.Source) (h : BinarySource.parse x=some src) :
    (mN x).length=src.variables ∧ (mCU x).length=src.clauses.length ∧
      (mAux x).length=CountingCNF.auxiliaryCount src.clauses := by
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
        obtain ⟨ws,hws,hiter⟩ := recordLoop_some clauseRec (liftCtx BinarySource.parseClause)
          (fun (item : W) (c : Complexity.SAT.Clause) => item=unary (c.length-1)) clause_hok cnt
          (pairWords (unary n) s2) cls (pairWords (unary n) []) []
          (by rw [readMany_ctx,unary_length,hf]; rfl)
        have eL : mL x=pairWords [true] (pairWords (pairWords (unary n) [])
            (encodeList (ws.reverse++[]))) := by
          rw [mL_eq,hmin,eN,eS2]; exact hiter
        have eAcc : mAcc x=encodeList ws.reverse := by simp [mAcc,eL]
        have eAux : (mAux x).length=CountingCNF.auxiliaryCount cls := by
          simp only [mAux,pairWith,constWord,eAcc,foldWord_spec]
          rw [foldl_append_length,List.map_reverse,List.sum_reverse,repList_aux_sum hws]
          simp
        have eCU : (mCU x).length=cnt := by
          rw [mCU,pairWith,capWord_spec,unary_length,hmin]
        have hlen := readMany_length _ cnt s2 cls [] hf
        refine ⟨?_,?_,eAux⟩
        · rw [eN,unary_length]
        · rw [eCU,hlen]
      next => simp at h
    next => simp at h
  next => simp at h

/-! ## The registered target -/

/-- Unary `V = n + aux + 1`. -/
def vU : W → W := catW mN (catW mAux (constWord [true]))
/-- Unary `M = m + 3·aux + 1`. -/
def mU : W → W := catW mCU (catW mAux (catW mAux (catW mAux (constWord [true]))))
/-- Unary `V + M + 4` (zero padding between the target and the separator columns). -/
def padU : W → W := catW vU (catW mU (constWord [true,true,true,true]))
/-- Unary `r = 2(V+M)+1`. -/
def rU : W → W := catW vU (catW mU (catW vU (catW mU (constWord [true]))))

/-- **The registered padded target**, little-endian binary. -/
def targetW : W → W :=
  catW (blockOf [false,false,true] mU)
    (catW (blockOf [true,false,false] vU)
      (catW (blockOf [false] padU) (blockOf [true,false] rU)))

theorem vU_polyTime : PolyTime vU :=
  catW_polyTime _ _ mN_polyTime (catW_polyTime _ _ mAux_polyTime (constWord_polyTime _))
theorem mU_polyTime : PolyTime mU :=
  catW_polyTime _ _ mCU_polyTime (catW_polyTime _ _ mAux_polyTime (catW_polyTime _ _ mAux_polyTime
    (catW_polyTime _ _ mAux_polyTime (constWord_polyTime _))))
theorem padU_polyTime : PolyTime padU :=
  catW_polyTime _ _ vU_polyTime (catW_polyTime _ _ mU_polyTime (constWord_polyTime _))
theorem rU_polyTime : PolyTime rU :=
  catW_polyTime _ _ vU_polyTime (catW_polyTime _ _ mU_polyTime (catW_polyTime _ _ vU_polyTime
    (catW_polyTime _ _ mU_polyTime (constWord_polyTime _))))

theorem targetW_polyTime : PolyTime targetW :=
  catW_polyTime _ _ (blockOf_polyTime _ _ mU_polyTime)
    (catW_polyTime _ _ (blockOf_polyTime _ _ vU_polyTime)
      (catW_polyTime _ _ (blockOf_polyTime _ _ padU_polyTime) (blockOf_polyTime _ _ rU_polyTime)))

/-- The value of the target word in terms of the two counts. -/
theorem targetW_value_counts (x : W) :
    value (targetW x)=4*ones8 (mU x).length+8^(mU x).length*(ones8 (vU x).length+
      2^(3*(vU x).length)*(2^((vU x).length+(mU x).length+4)*
        CountingSimplePadding.ones4 (2*((vU x).length+(mU x).length)+1))) := by
  have hp : (padU x).length=(vU x).length+(mU x).length+4 := by
    simp [padU,catW_spec,constWord]; omega
  have hr : (rU x).length=2*((vU x).length+(mU x).length)+1 := by
    simp [rU,catW_spec,constWord]; omega
  have e3 : ∀k : Nat, k*(0+1+1+1)=3*k := fun k => by omega
  have e1 : ∀k : Nat, k*(0+1)=k := fun k => by omega
  simp only [targetW,catW_spec,blockOf_spec,value_append,value_rep001,value_rep100,value_rep0,
    value_rep10,flatten_replicate_length,hp,hr,List.length_cons,List.length_nil]
  simp only [e3,e1,Nat.zero_add]
  rw [show (8:Nat)=2^3 from rfl,← Nat.pow_mul]

/-- The padded target of the unchanged compiler, in closed form (`V = n+aux+1`,
`M = m+3·aux+1`). -/
theorem separatedTarget_eq (n : Nat) (f : Complexity.SAT.CNF) :
    CountingSimplePadding.separatedTarget n f=
      8^(f.length+3*CountingCNF.auxiliaryCount f+1)*ones8 (n+CountingCNF.auxiliaryCount f+1)+
      4*ones8 (f.length+3*CountingCNF.auxiliaryCount f+1)+
      4^(2*((n+CountingCNF.auxiliaryCount f+1)+(f.length+3*CountingCNF.auxiliaryCount f+1))+1+1)*
        CountingSimplePadding.ones4
          (2*((n+CountingCNF.auxiliaryCount f+1)+(f.length+3*CountingCNF.auxiliaryCount f+1))+1) := by
  have hb : CountingCNF.balancedTarget n f=
      SATWeights.target (List.range (CountingCNF.targetVariables n f)) (CountingCNF.paddedCompile n f) :=
    rfl
  have ht := SATWeights.target_eq (List.range (CountingCNF.targetVariables n f))
    (CountingCNF.paddedCompile n f)
  have hpl := CountingCNF.paddedCompile_length n f
  have hbl := CountingCNF.balancedWeights_length n f
  have hsep : CountingSimplePadding.separatedTarget n f=
      CountingCNF.balancedTarget n f+CountingSimplePadding.defaultRadix (CountingCNF.balancedWeights n f)*
        CountingSimplePadding.ones4 (CountingCNF.balancedWeights n f).length := rfl
  have hrad : CountingSimplePadding.defaultRadix (CountingCNF.balancedWeights n f)=
      4^((CountingCNF.balancedWeights n f).length+1) := rfl
  have hvb : SATWeights.variableBlock (List.range (CountingCNF.targetVariables n f))
      (CountingCNF.paddedCompile n f)=8^(CountingCNF.paddedCompile n f).length*
        Radix.value 8 (List.replicate (List.range (CountingCNF.targetVariables n f)).length 1) := rfl
  have hcu : SATWeights.clauseUnit (CountingCNF.paddedCompile n f)=
      Radix.value 8 (List.replicate (CountingCNF.paddedCompile n f).length 1) := rfl
  have htv : CountingCNF.targetVariables n f=n+CountingCNF.auxiliaryCount f+1 := rfl
  have hr : 2*(n+f.length+4*CountingCNF.auxiliaryCount f+2)+1=
      2*((n+CountingCNF.auxiliaryCount f+1)+(f.length+3*CountingCNF.auxiliaryCount f+1))+1 := by omega
  rw [hsep,hrad,hb,ht,hvb,hcu,List.length_range,hpl,hbl,htv,hr]
  rfl

theorem pow_combine (a b : Nat) : 8^b*(2^(3*a)*2^(a+b+4))=4^(2*(a+b)+1+1) := by
  have h8 : (8:Nat)^b=2^(3*b) := by rw [Nat.pow_mul]
  have h4 : (4:Nat)^(2*(a+b)+1+1)=2^(2*(2*(a+b)+1+1)) := by rw [Nat.pow_mul]
  rw [h8,h4,← Nat.pow_add,← Nat.pow_add]
  congr 1
  omega

theorem closed_form (V M X : Nat) :
    4*ones8 M+8^M*(ones8 V+2^(3*V)*(2^(V+M+4)*X))=8^M*ones8 V+4*ones8 M+4^(2*(V+M)+1+1)*X := by
  rw [← pow_combine V M]
  simp only [Nat.mul_add,Nat.mul_assoc]
  omega

/-- **`TargetSpec`**: on every valid source word the registered target
is the padded target `srcT x` in binary. -/
theorem targetW_spec : Reg.TargetSpec targetW := by
  intro x src hx
  obtain ⟨hn,hm,ha⟩ := shape_counts x src hx
  have hv : (vU x).length=src.variables+CountingCNF.auxiliaryCount src.clauses+1 := by
    simp [vU,catW_spec,constWord,hn,ha]; omega
  have hM : (mU x).length=src.clauses.length+3*CountingCNF.auxiliaryCount src.clauses+1 := by
    simp [mU,catW_spec,constWord,hm,ha]; omega
  have hT : srcT x=CountingSimplePadding.separatedTarget src.variables src.clauses :=
    srcT_of_parse hx
  rw [hT,targetW_value_counts,separatedTarget_eq,closed_form,hv,hM]

/-- The `ntW` piece of `coreWOf` from the registered target. -/
def ntW : W → W := Reg.ntWOf targetW

theorem ntW_spec : Reg.NTSpec ntW := Reg.ntWOf_spec targetW targetW_spec
theorem ntW_polyTime : PolyTime ntW := Reg.ntWOf_polyTime targetW targetW_polyTime

end ConvexUnfolding.SectionI.Reg3
