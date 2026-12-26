import Bridge.PortWriteBase
import Bridge.EmitFormula

namespace Bridge.PortWrite
open Complexity SingleCut SingleCut.Marked ConvexUnfolding GateInit Emit
open SectionE.RegisteredPairMaps SectionF.RegisteredIteration
open SectionI.Reg (rangeW rangeW_polyTime)

theorem numeral (i : Nat) : SAT.writeNat i = NCLWord.unary i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [SAT.writeNat,ih,NCLWord.unary,List.replicate_succ,List.cons_append]

def scanLit (w : Word) := [w.headD false] ++ (amount w.tail ++ [false])

theorem scanLit_poly : PolyTime scanLit :=
  cat_poly (head_poly polyTime_id) (cat_poly (amount_poly.comp (tail_poly polyTime_id))
    (const_poly [false]))

@[simp] theorem scanLit_spec (l : SAT.Literal) (w : Word) :
    scanLit (SAT.encodeLiteral l ++ w) = SAT.encodeLiteral l := by
  simp [scanLit,SAT.encodeLiteral,numeral]
  rfl

@[simp] theorem advanceLit (l : SAT.Literal) (w : Word) :
    skipLit (SAT.encodeLiteral l ++ w) = w := by
  simp [skipLit,SAT.encodeLiteral,numeral]

def advance (w : Word) : Word :=
  let a := skipLit (after w)
  let b := skipLit a
  if w.tail.headD false then
    if w.tail.tail.headD false then skipLit b else b
  else a

theorem advance_poly : PolyTime advance := by
  have a := skipLit_poly.comp after_poly
  have b := skipLit_poly.comp a
  exact cond_poly (tail_poly polyTime_id)
    (cond_poly (tail_poly (tail_poly polyTime_id)) (skipLit_poly.comp b) b) a

theorem advance_bound (w : Word) : (advance w).length ≤ w.length := by
  have h (v : Word) : (skipLit v).length ≤ v.length :=
    Nat.le_trans (after_bound _) (by simp)
  have a := Nat.le_trans (h _) (after_bound w)
  have b := Nat.le_trans (h _) a
  unfold advance
  dsimp only
  split
  · split
    · exact Nat.le_trans (h _) b
    · exact b
  · exact a

theorem unwrap (c : SAT.Clause) (w : Word) :
    after (SAT.encodeClause c ++ w) = SAT.writeValues SAT.encodeLiteral c ++ w := by
  rw [SAT.encodeClause,SAT.writeList,numeral,List.append_assoc,after_unary]

theorem count2 (l : SAT.Literal) (c : SAT.Clause) (w : Word) :
    (SAT.encodeClause (l::c) ++ w).tail.headD false = !c.isEmpty := by
  cases c <;> rfl

theorem count3 (l m : SAT.Literal) (c : SAT.Clause) (w : Word) :
    (SAT.encodeClause (l::m::c) ++ w).tail.tail.headD false = !c.isEmpty := by
  cases c <;> rfl

theorem advance_spec (c : SAT.Clause) (w : Word) (hc : c.length ≤ 3) (ne : c ≠ []) :
    advance (SAT.encodeClause c ++ w) = w := by
  rcases cases_width c hc ne with ⟨a,rfl⟩|⟨a,b,rfl⟩|⟨a,b,d,rfl⟩ <;>
    simp only [advance,count2,count3,unwrap,SAT.writeValues,List.append_assoc,
      List.nil_append,advanceLit] <;> rfl

def atClause (h : Word → Word) (w : Word) :=
  h (pairWords (firstWord (firstWord w))
      (iterateWord advance (pairWords (secondWord (firstWord w)) (secondWord w))))

theorem atClause_poly {h : Word → Word} (hh : PolyTime h) : PolyTime (atClause h) :=
  hh.comp (pair_poly (firstWord_polyTime.comp firstWord_polyTime)
    ((iterateWord_polyTime_of_nonexpanding _ advance_poly advance_bound).comp
      (pair_poly (secondWord_polyTime.comp firstWord_polyTime) secondWord_polyTime)))

def scan (h : Word → Word) := concat (atClause h)
  (fun w => pairWords (firstWord w) (after (secondWord w)))
  (fun w => rangeW (amount (secondWord w)))

theorem scan_poly {h : Word → Word} (hh : PolyTime h) : PolyTime (scan h) :=
  concat_poly (atClause_poly hh) (pair_poly firstWord_polyTime (after_poly.comp secondWord_polyTime))
    (rangeW_polyTime.comp (amount_poly.comp secondWord_polyTime))

theorem enumerate_spec (h : Word → Word) (ctx : Word) (g : SAT.Clause → Word)
    (F : SAT.CNF) (good : Good F)
    (ok : ∀ c ∈ F, ∀ tail : Word, h (pairWords ctx (SAT.encodeClause c ++ tail)) = g c) :
    (List.range F.length).flatMap (fun i =>
      h (pairWords ctx (iter advance i (SAT.writeValues SAT.encodeClause F)))) = F.flatMap g := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    have t := ih ⟨fun d hd => good.1 d (by simp [hd]),fun d hd => good.2 d (by simp [hd])⟩
      (fun d hd => ok d (by simp [hd]))
    rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simp only [SAT.writeValues,iter_zero,iter_succ,
      advance_spec c _ (good.1 c (by simp)) (good.2 c (by simp)),List.flatMap_cons]
    rw [ok c (by simp),t]

theorem scan_spec (h : Word → Word) (ctx : Word) (g : SAT.Clause → Word)
    (F : SAT.CNF) (good : Good F)
    (ok : ∀ c ∈ F, ∀ tail : Word, h (pairWords ctx (SAT.encodeClause c ++ tail)) = g c) :
    scan h (pairWords ctx (SAT.encode F)) = F.flatMap g := by
  rw [scan,concat_spec _ _ _ _ _ (by
    rw [secondWord_pair,SAT.encode,SAT.writeList,numeral,amount_unary,range_spec])]
  simp only [SAT.encode,SAT.writeList,numeral,secondWord_pair,after_unary,firstWord_pair,
    List.flatMap_map,atClause,iterateWord_pair,ones_length]
  exact enumerate_spec h ctx g F good ok

end Bridge.PortWrite
