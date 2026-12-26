module

public import ConvexUnfolding.Nets.Registered.Parser
public import ConvexUnfolding.Nets.Registered.TruthRows
public import ConvexUnfolding.Nets.Registered.Counter2

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered padded compiled CNF (`CountingCNF.paddedCompile`) as data

Module `ConvexUnfolding.Nets.Registered.Compile`.

The unchanged compiler is
`paddedCompile n f = compile n f ++ [[⟨n + aux f, +⟩]]`,
`compile z (c::f) = compileClause z c ++ compile (z + (|c|-1)) f`,
`compileClause z [] = [[]]`, `compileClause z (l::rest) = chain z l rest`,
`chain z left [] = [[left]]`, `chain z left (r::rest) = orGate z left r ++ chain (z+1) ⟨z,+⟩ rest`.

Registered programs (offsets `z` in unary; literal words `pairWords [positive] var`, `var` binary):
* `gateW`: the three clauses of `orGate z l r`;
* `innerStep`: one gate of a chain whose left literal is `⟨z-1, +⟩` (counter loop, linear growth);
* `ccW`: `compileClause z c` on `pairWords (1^z) clauseWord` (cases `|c| = 0`, `1`, `≥ 2`; the
  first gate takes the clause's first literal as `left`, the rest is the inner loop);
  `ccW_size`: `|ccW w| ≤ K·(|w|+1)²` on every word, from `iter_counter_size`;
* `outerStep`: one source clause (counter loop with quadratic accumulator growth,
  `iterateWord_polyTime_of_counter2`); the offset grows by `|c| - 1` (clamped by `capWord`);
* `cnfW x`: the outer loop over `srcClausesW x` (`ConvexUnfolding.Nets.Registered.Parser`) from `z = n` (`mN x = 1^n`),
  then the forced clause `[⟨n + aux, +⟩]`.

Proved (every `PolyTime` on all input words):
* `cnfW_polyTime : PolyTime cnfW`;
* **`cnfW_spec : CnfSpec cnfW`** (`ConvexUnfolding.Nets.Registered.TruthRows`): on every valid word, `cnfW x` encodes
  `CountingCNF.paddedCompile src.variables src.clauses`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg3

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionE.RegisteredBooleanWords (combine combine_polyTime combine_spec)
open ConvexUnfolding.SectionE.RegisteredWordViews (tailWord tailWord_polyTime)
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList encodeList_length nonemptyWord
  nonemptyWord_spec nonemptyWord_polyTime)
open ConvexUnfolding.SectionG.HullIndexing (unary unary_length)
open ConvexUnfolding.SectionG.StreamTools (capWord capWord_spec capWord_polyTime)
open ConvexUnfolding.SectionI.Reg (ListRel lenW lenW_value lenW_polyTime succW succW_length
  catMapW catMapW_spec catMapW_polyTime)

/-! ## Literal words -/

theorem iter_succW_length : ∀(k : Nat) (a : Word), (iter succW k a).length≤a.length+2*k := by
  intro k
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    rw [iter_succ]
    have := ih (succW a)
    have := succW_length a
    omega

theorem lenW_length (w : Word) : (lenW w).length≤2*w.length := by
  have := iter_succW_length w.length []
  simpa [lenW,iterateWith,constWord] using this

/-- The literal `⟨|u|, +⟩`. -/
def posW (u : Word) : Word := pairWords [true] (lenW u)
/-- The literal `⟨|u|, −⟩`. -/
def negzW (u : Word) : Word := pairWords [false] (lenW u)
/-- Literal complement. -/
def negW : Word → Word := pairWith (combine (fun a _ => !a) firstWord firstWord) secondWord

theorem posW_polyTime : PolyTime posW :=
  pairWith_polyTime _ _ (constWord_polyTime [true]) lenW_polyTime
theorem negzW_polyTime : PolyTime negzW :=
  pairWith_polyTime _ _ (constWord_polyTime [false]) lenW_polyTime
theorem negW_polyTime : PolyTime negW :=
  pairWith_polyTime _ _ (combine_polyTime _ _ _ firstWord_polyTime firstWord_polyTime) secondWord_polyTime

theorem posW_rep (u : Word) : LitRep (posW u) ⟨u.length,true⟩ := ⟨_,rfl,lenW_value u⟩
theorem negzW_rep (u : Word) : LitRep (negzW u) ⟨u.length,false⟩ := ⟨_,rfl,lenW_value u⟩
theorem negW_rep {lw : Word} {l : Complexity.SAT.Literal} (h : LitRep lw l) :
    LitRep (negW lw) (CountingCNF.negate l) := by
  obtain ⟨v,rfl,hv⟩ := h
  refine ⟨v,?_,hv⟩
  simp [negW,pairWith,combine_spec,CountingCNF.negate]

theorem negW_length (w : Word) : (negW w).length≤w.length+3 := by
  have := secondWord_length_le' w
  simp [negW,pairWith,combine_spec]; omega
where
  secondWord_length_le' (w : Word) : (secondWord w).length≤w.length := by
    have := pairShape' w; omega

theorem litRep_of_litRep2 {lw : Word} {l : Complexity.SAT.Literal} (h : LitRep2 lw l) : LitRep lw l := by
  obtain ⟨v,e,hv,_⟩ := h; exact ⟨v,e,hv⟩

/-! ## One gate -/

/-- The clause words of `orGate |z| l r`. -/
def gateList (z lw rw : Word) : List Word :=
  [encodeList [negW lw,posW z],encodeList [negW rw,posW z],encodeList [lw,rw,negzW z]]

/-- Registered `orGate`. -/
def gateW (zf lf rf : Word → Word) : Word → Word :=
  listOf [listOf [fun a => negW (lf a),fun a => posW (zf a)],listOf [fun a => negW (rf a),fun a => posW (zf a)],
    listOf [lf,rf,fun a => negzW (zf a)]]

theorem gateW_eq (zf lf rf : Word → Word) (a : Word) :
    gateW zf lf rf a=encodeList (gateList (zf a) (lf a) (rf a)) := by
  simp [gateW,listOf_spec,gateList]

theorem gateW_polyTime (zf lf rf : Word → Word) (hz : PolyTime zf) (hl : PolyTime lf) (hr : PolyTime rf) :
    PolyTime (gateW zf lf rf) := by
  have hnl : PolyTime (fun a => negW (lf a)) := polyTime_comp (g:=negW) negW_polyTime hl
  have hnr : PolyTime (fun a => negW (rf a)) := polyTime_comp (g:=negW) negW_polyTime hr
  have hp : PolyTime (fun a => posW (zf a)) := polyTime_comp (g:=posW) posW_polyTime hz
  have hn : PolyTime (fun a => negzW (zf a)) := polyTime_comp (g:=negzW) negzW_polyTime hz
  apply listOf_polyTime
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · apply listOf_polyTime; intro g hg; simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl <;> assumption
  · apply listOf_polyTime; intro g hg; simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl <;> assumption
  · apply listOf_polyTime; intro g hg; simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl <;> assumption

theorem gateList_rep (z lw rw : Word) (l r : Complexity.SAT.Literal) (hl : LitRep lw l) (hr : LitRep rw r) :
    ListRel ClauseRep (gateList z lw rw) (CountingCNF.orGate z.length l r) := by
  refine ListRel.cons ⟨_,rfl,?_⟩ (ListRel.cons ⟨_,rfl,?_⟩ (ListRel.cons ⟨_,rfl,?_⟩ ListRel.nil))
  · exact ListRel.cons (negW_rep hl) (ListRel.cons (posW_rep z) ListRel.nil)
  · exact ListRel.cons (negW_rep hr) (ListRel.cons (posW_rep z) ListRel.nil)
  · exact ListRel.cons hl (ListRel.cons hr (ListRel.cons (negzW_rep z) ListRel.nil))

theorem gateList_length (z lw rw : Word) :
    (encodeList (gateList z lw rw)).length≤30*z.length+10*lw.length+10*rw.length+100 := by
  have h1 := lenW_length z
  have h2 := negW_length lw
  have h3 := negW_length rw
  simp only [gateList,encodeList,pairWords_len,posW,negzW,List.length_nil,List.length_cons]
  omega

/-! ## The inner chain loop (left literal `⟨z-1, +⟩`) -/

def zA (a : Word) : Word := firstWord (firstWord a)
def rA (a : Word) : Word := secondWord (firstWord a)

/-- Loop state `pairWords (pairWords (1^z) restLiterals) acc`. -/
def innerStep : Word → Word :=
  condWord (fun a => nonemptyWord (rA a))
    (pairWith (pairWith (catF zA (constWord [true])) (fun a => secondWord (rA a)))
      (catF secondWord (gateW zA (fun a => posW (tailWord (zA a))) (fun a => firstWord (rA a)))))
    (pairWith firstWord secondWord)

theorem zA_polyTime : PolyTime zA := firstWord_polyTime.comp firstWord_polyTime
theorem rA_polyTime : PolyTime rA := secondWord_polyTime.comp firstWord_polyTime

theorem innerStep_polyTime : PolyTime innerStep :=
  condWord_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime rA_polyTime)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ (catF_polyTime _ _ zA_polyTime (constWord_polyTime _))
      (polyTime_comp (g:=secondWord) secondWord_polyTime rA_polyTime))
      (catF_polyTime _ _ secondWord_polyTime (gateW_polyTime _ _ _ zA_polyTime
        (polyTime_comp (g:=posW) posW_polyTime (polyTime_comp (g:=tailWord) tailWord_polyTime zA_polyTime))
        (polyTime_comp (g:=firstWord) firstWord_polyTime rA_polyTime))))
    (pairWith_polyTime _ _ firstWord_polyTime secondWord_polyTime)

theorem innerStep_shape (a : Word) :
    innerStep a=pairWords (firstWord (innerStep a)) (secondWord (innerStep a)) := by
  rw [innerStep,condWord_spec]; split <;> simp [pairWith]

theorem innerStep_h1 (a : Word) : (firstWord (innerStep a)).length≤(firstWord a).length+3 := by
  have h := pairShape' (firstWord a)
  have h2 := pairShape' (rA a)
  rw [innerStep,condWord_spec]
  split
  · simp only [pairWith,firstWord_pair,catF_spec,constWord,pairWords_len,List.length_append,
      List.length_cons,List.length_nil]
    simp only [zA,rA] at h h2 ⊢
    omega
  · simp [pairWith]

theorem innerStep_h2 (a : Word) :
    (secondWord (innerStep a)).length≤(secondWord a).length+40*(firstWord a).length+140 := by
  have h := pairShape' (firstWord a)
  have h2 := pairShape' (rA a)
  rw [innerStep,condWord_spec]
  split
  · simp only [pairWith,secondWord_pair,catF_spec,List.length_append,gateW_eq]
    have hg := gateList_length (zA a) (posW (tailWord (zA a))) (firstWord (rA a))
    have hl := lenW_length (tailWord (zA a))
    have ht : (tailWord (zA a)).length≤(zA a).length := by simp [tailWord]
    have hp : (posW (tailWord (zA a))).length=3+(lenW (tailWord (zA a))).length := by
      simp [posW]
    simp only [zA,rA] at h h2 hg hl ht hp ⊢
    omega
  · simp only [pairWith,secondWord_pair]; omega

theorem innerStep_iter_polyTime : PolyTime (iterateWord innerStep) :=
  iterateWord_polyTime_of_counter innerStep innerStep_polyTime 40 140 innerStep_shape
    (fun a => by have := innerStep_h1 a; omega) innerStep_h2

theorem innerStep_size (i : Nat) (a : Word) :
    (iter innerStep i a).length≤(4+3*140+40+40*140)*((a.length+i+1)*(a.length+i+1)) :=
  iter_counter_size innerStep 40 140 innerStep_shape (fun a => by have := innerStep_h1 a; omega) innerStep_h2 i a

theorem innerStep_cons (z w lws acc : Word) :
    innerStep (pairWords (pairWords z (pairWords w lws)) acc)=
      pairWords (pairWords (z++[true]) lws) (acc++encodeList (gateList z (posW (tailWord z)) w)) := by
  have hne : (pairWords w lws)≠[] := by simp [pairWords]
  simp [innerStep,condWord_spec,nonemptyWord_spec,rA,zA,pairWith,catF_spec,constWord,gateW_eq,hne]

theorem innerStep_nil (z acc : Word) : innerStep (pairWords (pairWords z []) acc)=pairWords (pairWords z []) acc := by
  simp [innerStep,condWord_spec,nonemptyWord_spec,rA,pairWith]

theorem posW_tail_rep (z : Word) : LitRep (posW (tailWord z)) ⟨z.length-1,true⟩ := by
  have := posW_rep (tailWord z); simpa [tailWord] using this

theorem inner_loop : ∀(lws : List Word) (rest : Complexity.SAT.Clause), ListRel LitRep lws rest →
    ∀(z acc : Word) (extra : Nat), ∃out : List Word,
      iter innerStep (lws.length+extra) (pairWords (pairWords z (encodeList lws)) acc)=
        pairWords (pairWords (z++List.replicate lws.length true) []) (acc++encodeList out) ∧
      ListRel ClauseRep (out++[encodeList [posW (tailWord (z++List.replicate lws.length true))]])
        (CountingCNF.chain z.length ⟨z.length-1,true⟩ rest) := by
  intro lws rest h
  induction h with
  | nil =>
    intro z acc extra
    refine ⟨[],?_,?_⟩
    · simp only [List.length_nil,Nat.zero_add,List.replicate_zero,List.append_nil,encodeList]
      exact iter_fix' _ _ (innerStep_nil z acc) extra
    · simp only [List.nil_append,List.length_nil,List.replicate_zero,List.append_nil]
      exact ListRel.cons ⟨_,rfl,ListRel.cons (posW_tail_rep z) ListRel.nil⟩ ListRel.nil
  | @cons w r lws rest hw _ ih =>
    intro z acc extra
    obtain ⟨out,e1,e2⟩ := ih (z++[true]) (acc++encodeList (gateList z (posW (tailWord z)) w)) extra
    refine ⟨gateList z (posW (tailWord z)) w++out,?_,?_⟩
    · rw [List.length_cons,show lws.length+1+extra=(lws.length+extra)+1 by omega,iter_succ]
      show iter innerStep (lws.length+extra) (innerStep (pairWords (pairWords z (pairWords w (encodeList lws))) acc))=_
      rw [innerStep_cons,e1]
      simp [List.append_assoc,encodeList_append,List.replicate_succ]
    · have hz : (z++[true]).length=z.length+1 := by simp
      rw [hz] at e2
      simp only [Nat.add_sub_cancel] at e2
      have ee : z++List.replicate (lws.length+1) true=z++[true]++List.replicate lws.length true := by
        rw [List.replicate_succ,← List.singleton_append,List.append_assoc]
      rw [List.length_cons,ee,List.append_assoc]
      show ListRel ClauseRep _ (CountingCNF.orGate z.length ⟨z.length-1,true⟩ r++
        CountingCNF.chain (z.length+1) ⟨z.length,true⟩ rest)
      exact lr_append (gateList_rep z _ w _ r (posW_tail_rep z) hw) e2
where
  iter_fix' (f : Word → Word) (a : Word) (h : f a=a) : ∀k, iter f k a=a := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [iter_succ,h,ih]

/-! ## One source clause -/

/-- Literal-count word of the inner loop: the clause's literals after the first two. -/
def cntW (w : Word) : Word := secondWord (secondWord (secondWord w))

/-- Initial inner state for a clause of at least two literals. -/
def innerInit : Word → Word :=
  pairWith (pairWith (catF firstWord (constWord [true])) cntW) (constWord [])

/-- Final inner state. -/
def innerFin : Word → Word := iterateWith innerStep innerInit cntW

/-- Output of the inner loop: the gates and the final unit clause. -/
def innerOut : Word → Word :=
  catF (fun w => secondWord (innerFin w)) (listOf [listOf [fun w => posW (tailWord (zA (innerFin w)))]])

/-- Registered `compileClause |z| c` on `pairWords (1^z) clauseWord`. -/
def ccW : Word → Word :=
  condWord (fun w => nonemptyWord (secondWord w))
    (condWord (fun w => nonemptyWord (secondWord (secondWord w)))
      (catF (gateW firstWord (fun w => firstWord (secondWord w)) (fun w => firstWord (secondWord (secondWord w))))
        innerOut)
      (fun w => encodeList [encodeList [firstWord (secondWord w)]]))
    (constWord (encodeList [encodeList []]))

theorem innerOut_polyTime : PolyTime innerOut := by
  have hc : PolyTime cntW := secondWord_polyTime.comp (secondWord_polyTime.comp secondWord_polyTime)
  have hi : PolyTime innerFin :=
    iterateWith_polyTime innerStep innerInit cntW innerStep_iter_polyTime
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ (catF_polyTime _ _ firstWord_polyTime
        (constWord_polyTime _)) hc) (constWord_polyTime _)) hc
  have hp : PolyTime (fun w => posW (tailWord (zA (innerFin w)))) :=
    polyTime_comp (g:=fun v => posW (tailWord (zA v)))
      (polyTime_comp (g:=posW) posW_polyTime (polyTime_comp (g:=tailWord) tailWord_polyTime zA_polyTime)) hi
  exact catF_polyTime _ _ (polyTime_comp (g:=secondWord) secondWord_polyTime hi)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ hp (constWord_polyTime _)) (constWord_polyTime _))

theorem ccW_polyTime : PolyTime ccW := by
  have h1 : PolyTime (fun w => firstWord (secondWord w)) := firstWord_polyTime.comp secondWord_polyTime
  have h2 : PolyTime (fun w => firstWord (secondWord (secondWord w))) :=
    firstWord_polyTime.comp (secondWord_polyTime.comp secondWord_polyTime)
  exact condWord_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime secondWord_polyTime)
    (condWord_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime
        (secondWord_polyTime.comp secondWord_polyTime))
      (catF_polyTime _ _ (gateW_polyTime _ _ _ firstWord_polyTime h1 h2) innerOut_polyTime)
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ h1 (constWord_polyTime _)) (constWord_polyTime _)))
    (constWord_polyTime _)

/-- The clause words of `compileClause |z| c`. -/
theorem ccW_spec (z : Word) (lws : List Word) (c : Complexity.SAT.Clause) (h : ListRel LitRep lws c) :
    ∃out, ccW (pairWords z (encodeList lws))=encodeList out ∧
      ListRel ClauseRep out (CountingCNF.compileClause z.length c) := by
  cases h with
  | nil =>
    refine ⟨[encodeList []],?_,ListRel.cons ⟨[],rfl,ListRel.nil⟩ ListRel.nil⟩
    simp [ccW,condWord_spec,nonemptyWord_spec,constWord,encodeList]
  | @cons w0 l0 lws1 c1 h0 h1 =>
    cases h1 with
    | nil =>
      refine ⟨[encodeList [w0]],?_,ListRel.cons ⟨[w0],rfl,ListRel.cons h0 ListRel.nil⟩ ListRel.nil⟩
      have hne : pairWords w0 []≠[] := by simp [pairWords]
      simp only [ccW,condWord_spec,nonemptyWord_spec,encodeList,secondWord_pair,firstWord_pair,hne,ne_eq,
        not_false_eq_true,decide_true,decide_false,List.headD_cons,ite_true,ite_false,not_true_eq_false,
        Bool.false_eq_true]
    | @cons w1 l1 lws2 c2 hw1 h2 =>
      have hE := encodeList_length lws2
      obtain ⟨out,e1,e2⟩ := inner_loop lws2 c2 h2 (z++[true]) [] ((encodeList lws2).length-lws2.length)
      have hfin : innerFin (pairWords z (pairWords w0 (pairWords w1 (encodeList lws2))))=
          pairWords (pairWords (z++[true]++List.replicate lws2.length true) []) ([]++encodeList out) := by
        have hii : innerInit (pairWords z (pairWords w0 (pairWords w1 (encodeList lws2))))=
            pairWords (pairWords (z++[true]) (encodeList lws2)) [] := by
          simp [innerInit,pairWith,catF_spec,constWord,cntW]
        have hc : (cntW (pairWords z (pairWords w0 (pairWords w1 (encodeList lws2))))).length=
            lws2.length+((encodeList lws2).length-lws2.length) := by
          simp only [cntW,secondWord_pair]; omega
        show iter innerStep (cntW _).length (innerInit _)=_
        rw [hc,hii]
        exact e1
      have hio : innerOut (pairWords z (pairWords w0 (pairWords w1 (encodeList lws2))))=
          encodeList out++encodeList [encodeList [posW (tailWord (z++[true]++List.replicate lws2.length true))]] := by
        simp only [innerOut,catF_spec,listOf_spec,hfin,List.map_cons,List.map_nil,zA,firstWord_pair,
          secondWord_pair,List.nil_append]
      refine ⟨gateList z w0 w1++(out++[encodeList [posW (tailWord (z++[true]++List.replicate lws2.length true))]]),?_,?_⟩
      · have hne1 : pairWords w0 (pairWords w1 (encodeList lws2))≠[] := by simp [pairWords]
        have hne2 : pairWords w1 (encodeList lws2)≠[] := by simp [pairWords]
        show ccW (pairWords z (pairWords w0 (pairWords w1 (encodeList lws2))))=_
        simp only [ccW,condWord_spec,nonemptyWord_spec,secondWord_pair,hne1,hne2,ne_eq,
          not_false_eq_true,decide_true,List.headD_cons,ite_true,catF_spec,gateW_eq,firstWord_pair]
        rw [hio,← encodeList_append,← encodeList_append]
      · have hz : (z++[true]).length=z.length+1 := by simp
        rw [hz] at e2
        simp only [Nat.add_sub_cancel] at e2
        show ListRel ClauseRep _ (CountingCNF.orGate z.length l0 l1++
          CountingCNF.chain (z.length+1) ⟨z.length,true⟩ c2)
        exact lr_append (gateList_rep z w0 w1 l0 l1 h0 hw1) e2

/-! ### Size of one compiled clause, on every word -/

theorem innerOut_length (w : Word) : (innerOut w).length≤9*(innerFin w).length+20 := by
  have e : innerOut w=secondWord (innerFin w)++encodeList [encodeList [posW (tailWord (zA (innerFin w)))]] := by
    simp [innerOut,catF_spec,listOf_spec]
  rw [e]
  have a1 := lenW_length (tailWord (zA (innerFin w)))
  have a2 := pairShape' (innerFin w)
  have a3 := pairShape' (firstWord (innerFin w))
  have a4 : (tailWord (zA (innerFin w))).length≤(zA (innerFin w)).length := by simp [tailWord]
  simp only [List.length_append,encodeList,pairWords_len,posW,List.length_cons,List.length_nil]
  simp only [zA] at a4 a1 ⊢
  omega

theorem ccW_size (w : Word) : (ccW w).length≤4000000*((w.length+1)*(w.length+1)) := by
  have hY : w.length+1≤(w.length+1)*(w.length+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hs := pairShape' w
  have hs2 := pairShape' (secondWord w)
  have hs3 := pairShape' (secondWord (secondWord w))
  rw [ccW,condWord_spec]
  split
  · rw [condWord_spec]
    split
    · rw [catF_spec,List.length_append,gateW_eq]
      have hg := gateList_length (firstWord w) (firstWord (secondWord w)) (firstWord (secondWord (secondWord w)))
      have hI : (innerInit w).length≤3*w.length+7 := by
        simp only [innerInit,pairWith,catF_spec,constWord,cntW,pairWords_len,List.length_append,
          List.length_cons,List.length_nil]
        omega
      have hm : (cntW w).length≤w.length := by simp only [cntW]; omega
      have hfin := innerStep_size (cntW w).length (innerInit w)
      have hFd : innerFin w=iter innerStep (cntW w).length (innerInit w) := rfl
      rw [← hFd] at hfin
      have hX : (innerInit w).length+(cntW w).length+1≤8*(w.length+1) := by omega
      have hXX : ((innerInit w).length+(cntW w).length+1)*((innerInit w).length+(cntW w).length+1)≤
          64*((w.length+1)*(w.length+1)) := by
        have := Nat.mul_le_mul hX hX
        rw [show 8*(w.length+1)*(8*(w.length+1))=64*((w.length+1)*(w.length+1)) by
          rw [Nat.mul_mul_mul_comm]] at this
        exact this
      have hO := innerOut_length w
      have hFb : (innerFin w).length≤6064*(64*((w.length+1)*(w.length+1))) :=
        Nat.le_trans hfin (Nat.mul_le_mul_left 6064 hXX)
      omega
    · simp only [encodeList,pairWords_len,List.length_nil]
      omega
  · simp [constWord,encodeList]
    omega

/-! ## The outer loop over the source clauses -/

/-- The unary `|c| - 1`, clamped at the clause word's length. -/
def auxU (a : Word) : Word :=
  capWord (pairWith (fun a => lenW (tailWord (catMapW (constWord [true]) (firstWord (rA a)))))
    (fun a => firstWord (rA a)) a)

/-- Loop state `pairWords (pairWords (1^z) restClauses) acc`. -/
def outerStep : Word → Word :=
  condWord (fun a => nonemptyWord (rA a))
    (pairWith (pairWith (catF zA auxU) (fun a => secondWord (rA a)))
      (catF secondWord (fun a => ccW (pairWords (zA a) (firstWord (rA a))))))
    (pairWith firstWord secondWord)

theorem auxU_polyTime : PolyTime auxU :=
  polyTime_comp (g:=capWord) capWord_polyTime (pairWith_polyTime _ _
    (polyTime_comp (g:=lenW) lenW_polyTime (polyTime_comp (g:=tailWord) tailWord_polyTime
      (polyTime_comp (g:=catMapW (constWord [true]))
        (catMapW_polyTime _ (constWord_polyTime _) 0 1 (fun x => by simp [constWord]))
        (firstWord_polyTime.comp rA_polyTime))))
    (firstWord_polyTime.comp rA_polyTime))

theorem auxU_length (a : Word) : (auxU a).length≤(firstWord (rA a)).length := by
  simp only [auxU,pairWith,capWord_spec,unary_length]
  exact Nat.min_le_right _ _

theorem outerStep_polyTime : PolyTime outerStep :=
  condWord_polyTime _ _ _ (polyTime_comp (g:=nonemptyWord) nonemptyWord_polyTime rA_polyTime)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ (catF_polyTime _ _ zA_polyTime auxU_polyTime)
      (polyTime_comp (g:=secondWord) secondWord_polyTime rA_polyTime))
      (catF_polyTime _ _ secondWord_polyTime (polyTime_comp (g:=ccW) ccW_polyTime
        (pairWith_polyTime _ _ zA_polyTime (firstWord_polyTime.comp rA_polyTime)))))
    (pairWith_polyTime _ _ firstWord_polyTime secondWord_polyTime)

theorem outerStep_shape (a : Word) :
    outerStep a=pairWords (firstWord (outerStep a)) (secondWord (outerStep a)) := by
  rw [outerStep,condWord_spec]; split <;> simp [pairWith]

theorem outerStep_h1 (a : Word) : (firstWord (outerStep a)).length≤(firstWord a).length+1 := by
  have h := pairShape' (firstWord a)
  have h2 := pairShape' (rA a)
  have h3 := auxU_length a
  rw [outerStep,condWord_spec]
  split
  · simp only [pairWith,firstWord_pair,catF_spec,pairWords_len,List.length_append]
    simp only [zA,rA] at h h2 h3 ⊢
    omega
  · simp [pairWith]

theorem outerStep_h2 (a : Word) : (secondWord (outerStep a)).length≤(secondWord a).length+
    16000000*(((firstWord a).length+1)*((firstWord a).length+1)) := by
  have h := pairShape' (firstWord a)
  have h2 := pairShape' (rA a)
  rw [outerStep,condWord_spec]
  split
  · simp only [pairWith,secondWord_pair,catF_spec,List.length_append]
    have hc := ccW_size (pairWords (zA a) (firstWord (rA a)))
    have hl : (pairWords (zA a) (firstWord (rA a))).length+1≤2*((firstWord a).length+1) := by
      simp only [pairWords_len]; simp only [zA,rA] at h h2 ⊢; omega
    have hsq := Nat.mul_le_mul hl hl
    rw [show 2*((firstWord a).length+1)*(2*((firstWord a).length+1))=
      4*(((firstWord a).length+1)*((firstWord a).length+1)) by rw [Nat.mul_mul_mul_comm]] at hsq
    have := Nat.mul_le_mul_left 4000000 hsq
    omega
  · simp [pairWith]

theorem outerStep_iter_polyTime : PolyTime (iterateWord outerStep) :=
  iterateWord_polyTime_of_counter2 outerStep outerStep_polyTime 16000000 1 outerStep_shape outerStep_h1
    outerStep_h2

theorem flatMap_const (lws : List Word) : lws.flatMap (constWord [true])=List.replicate lws.length true := by
  induction lws with
  | nil => rfl
  | cons w lws ih => simp [constWord,ih,List.replicate_succ]

theorem outerStep_cons (z cw cws acc : Word) (lws : List Word) (hcw : cw=encodeList lws) :
    outerStep (pairWords (pairWords z (pairWords cw cws)) acc)=
      pairWords (pairWords (z++List.replicate (lws.length-1) true) cws) (acc++ccW (pairWords z cw)) := by
  have hne : (pairWords cw cws)≠[] := by simp [pairWords]
  have ha : auxU (pairWords (pairWords z (pairWords cw cws)) acc)=List.replicate (lws.length-1) true := by
    simp only [auxU,pairWith,rA,firstWord_pair,secondWord_pair,capWord_spec,lenW_value,hcw,catMapW_spec,
      flatMap_const,tailWord,List.tail_replicate,List.length_replicate,unary]
    have := encodeList_length lws
    congr 1; omega
  simp only [outerStep,condWord_spec,nonemptyWord_spec,rA,zA,firstWord_pair,secondWord_pair,hne,ne_eq,
    not_false_eq_true,decide_true,List.headD_cons,ite_true,pairWith,catF_spec]
  rw [show auxU (pairWords (pairWords z (pairWords cw cws)) acc)=List.replicate (lws.length-1) true from ha]

theorem outerStep_nil (z acc : Word) : outerStep (pairWords (pairWords z []) acc)=pairWords (pairWords z []) acc := by
  simp [outerStep,condWord_spec,nonemptyWord_spec,rA,pairWith]

/-- A source clause word with value-represented literals. -/
def ClauseRepS (cw : Word) (c : Complexity.SAT.Clause) : Prop :=
  ∃lws, cw=encodeList lws ∧ ListRel LitRep lws c

theorem outer_loop : ∀(cws : List Word) (f : Complexity.SAT.CNF), ListRel ClauseRepS cws f →
    ∀(z acc : Word) (extra : Nat), ∃out : List Word,
      iter outerStep (cws.length+extra) (pairWords (pairWords z (encodeList cws)) acc)=
        pairWords (pairWords (z++List.replicate (CountingCNF.auxiliaryCount f) true) []) (acc++encodeList out) ∧
      ListRel ClauseRep out (CountingCNF.compile z.length f) := by
  intro cws f h
  induction h with
  | nil =>
    intro z acc extra
    refine ⟨[],?_,ListRel.nil⟩
    simp only [List.length_nil,Nat.zero_add,CountingCNF.auxiliaryCount,List.replicate_zero,List.append_nil,
      encodeList]
    exact inner_loop.iter_fix' _ _ (outerStep_nil z acc) extra
  | @cons cw c cws f hc _ ih =>
    intro z acc extra
    obtain ⟨lws,rfl,hl⟩ := hc
    obtain ⟨o1,e1,r1⟩ := ccW_spec z lws c hl
    have hlen := ListRel.length_eq hl
    obtain ⟨out,e2,r2⟩ := ih (z++List.replicate (c.length-1) true) (acc++encodeList o1) extra
    refine ⟨o1++out,?_,?_⟩
    · rw [List.length_cons,show cws.length+1+extra=(cws.length+extra)+1 by omega,iter_succ]
      show iter outerStep (cws.length+extra)
        (outerStep (pairWords (pairWords z (pairWords (encodeList lws) (encodeList cws))) acc))=_
      rw [outerStep_cons z _ _ acc lws rfl,e1,hlen,e2,List.append_assoc,List.replicate_append_replicate,
        encodeList_append,List.append_assoc]
      rfl
    · have hz : (z++List.replicate (c.length-1) true).length=z.length+CountingCNF.clauseAux c := by
        simp [CountingCNF.clauseAux]
      rw [hz] at r2
      exact lr_append r1 r2

/-! ## The registered padded compiled CNF -/

/-- Outer loop from `z = n`. -/
def outerFin (x : Word) : Word :=
  iterateWith outerStep (pairWith (pairWith SectionH.Reduction.SourceShape.mN srcClausesW) (constWord []))
    srcClausesW x

/-- **The registered padded compiled CNF.** -/
def cnfW : Word → Word := catF (fun x => secondWord (outerFin x))
  (fun x => encodeList [encodeList [posW (zA (outerFin x))]])

theorem cnfW_polyTime : PolyTime cnfW := by
  have hf : PolyTime outerFin :=
    iterateWith_polyTime _ _ _ outerStep_iter_polyTime
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ SectionH.Reduction.SourceShape.mN_polyTime
        srcClausesW_polyTime) (constWord_polyTime _)) srcClausesW_polyTime
  have hp : PolyTime (fun x => posW (zA (outerFin x))) :=
    polyTime_comp (g:=fun v => posW (zA v)) (polyTime_comp (g:=posW) posW_polyTime zA_polyTime) hf
  exact catF_polyTime _ _ (polyTime_comp (g:=secondWord) secondWord_polyTime hf)
    (pairWith_polyTime _ _ (pairWith_polyTime _ _ hp (constWord_polyTime _)) (constWord_polyTime _))

theorem lr_mono {α β : Type} {R S : α → β → Prop} (hRS : ∀a b, R a b → S a b) :
    ∀{as : List α} {bs : List β}, ListRel R as bs → ListRel S as bs := by
  intro as bs h
  induction h with
  | nil => exact ListRel.nil
  | cons hab _ ih => exact ListRel.cons (hRS _ _ hab) ih

/-- **`CnfSpec`**: the registered padded compiled CNF on every valid word. -/
theorem cnfW_spec : CnfSpec cnfW := by
  intro x src hx
  obtain ⟨cws,ec,rc⟩ := srcClausesW_spec x src hx
  have hN := mN_spec x src hx
  have rcs : ListRel ClauseRepS cws src.clauses :=
    lr_mono (fun cw c h => by
      obtain ⟨lws,e,hl⟩ := h
      exact ⟨lws,e,lr_mono (fun _ _ hh => litRep_of_litRep2 hh) hl⟩) rc
  obtain ⟨out,e1,r1⟩ := outer_loop cws src.clauses rcs (unary src.variables) []
    ((encodeList cws).length-cws.length)
  have hfin : outerFin x=pairWords (pairWords (unary src.variables++
      List.replicate (CountingCNF.auxiliaryCount src.clauses) true) []) ([]++encodeList out) := by
    have hcnt : (srcClausesW x).length=cws.length+((encodeList cws).length-cws.length) := by
      have := encodeList_length cws; rw [ec]; omega
    simp only [outerFin,iterateWith,pairWith,constWord,hN,ec]
    rw [← ec,hcnt,ec]
    exact e1
  refine ⟨out++[encodeList [posW (unary src.variables++
      List.replicate (CountingCNF.auxiliaryCount src.clauses) true)]],?_,?_⟩
  · simp only [cnfW,catF_spec,hfin,secondWord_pair,zA,firstWord_pair,List.nil_append,encodeList_append]
  · rw [unary_length] at r1
    show ListRel ClauseRep _ (CountingCNF.compile src.variables src.clauses++
      [[⟨src.variables+CountingCNF.auxiliaryCount src.clauses,true⟩]])
    refine lr_append r1 (ListRel.cons ⟨_,rfl,ListRel.cons ?_ ListRel.nil⟩ ListRel.nil)
    have := posW_rep (unary src.variables++List.replicate (CountingCNF.auxiliaryCount src.clauses) true)
    simpa using this

end ConvexUnfolding.SectionI.Reg3
