import Bridge.SourceFlip

namespace Bridge.Ladder
open Complexity SAT ThreeSAT ChainThreeSAT SingleCut SourceFlip

private def sweep (x y : Assignment) (t : Nat) : Assignment :=
  fun i => if i < t then x i && y i else x i

private theorem sweep_lit {x y : Assignment} (t : Nat) {l : Literal}
    (eq : x l.var = y l.var) : evalLiteral (sweep x y t) l = evalLiteral x l := by
  simp [evalLiteral,sweep,eq]

private theorem at_link {k t : Nat} {l : Literal} {x y : Assignment}
    (eq : x l.var = y l.var)
    (hx : evalClause x (implicationClause k l) = true)
    (hy : evalClause y (implicationClause k l) = true) :
    evalClause (sweep x y t) (implicationClause k l) = true := by
  have el : evalLiteral y l = evalLiteral x l := by simp [evalLiteral,eq]
  simp only [implicationClause,evalClause_cons,evalClause_nil,eval_pos,eval_neg,
    Bool.or_false,sweep_lit t eq,el] at hx hy ⊢
  by_cases e : k+1 < t
  · simp only [sweep,ite_eq_left e,ite_eq_left (show k < t by omega)]
    grind
  · simp only [sweep,ite_eq_right e]
    split <;> grind

private theorem sweep_end {c : Clause} {x y : Assignment} {n : Nat} (t : Nat)
    (agree : ∀ l ∈ c, x l.var = y l.var)
    (hx : evalCNF x (chainEnd n c) = true) (hy : evalCNF y (chainEnd n c) = true) :
    evalCNF (sweep x y t) (chainEnd n c) = true := by
  induction c generalizing n with
  | nil =>
    have eq : x n = false := by simpa [chainEnd] using hx
    simp [chainEnd,sweep,eq]
  | cons l c ih =>
    simp only [chainEnd,evalCNF_append,evalCNF_cons,evalCNF_nil,Bool.and_true,
      Bool.and_eq_true] at hx hy ⊢
    exact ⟨ih (fun m hm => agree m (by simp [hm])) hx.1 hy.1,
      at_link (agree l (by simp)) hx.2 hy.2⟩

private theorem sweep_preserves {F : CNF} {x y : Assignment} {n : Nat} (t : Nat)
    (agree : ∀ c ∈ F, ∀ l ∈ c, x l.var = y l.var)
    (hx : evalCNF x (chainCNF n F) = true) (hy : evalCNF y (chainCNF n F) = true) :
    evalCNF (sweep x y t) (chainCNF n F) = true := by
  induction F generalizing n with
  | nil => rfl
  | cons c F ih =>
    simp only [chainCNF, chainClause,evalCNF_append,Bool.and_eq_true] at hx hy ⊢
    refine ⟨ih (fun d hd => agree d (by simp [hd])) hx.1 hy.1,
      sweep_end t (agree c (by simp)) hx.2.1 hy.2.1, ?_⟩
    have a : x n = true := by simpa using hx.2.2
    have b : y n = true := by simpa using hy.2.2
    simp [sweep,a,b]

private theorem sweep_path {F : CNF} {x y : Assignment} {n : Nat}
    (agree : ∀ c ∈ F, ∀ l ∈ c, x l.var = y l.var)
    (hx : evalCNF x (chainCNF n F) = true) (hy : evalCNF y (chainCNF n F) = true)
    (t : Nat) : Reach (SourceFlip.Step (chainCNF n F)) x (sweep x y t) := by
  induction t with
  | zero =>
    have e : sweep x y 0 = x := by funext i; simp [sweep]
    rw [e]
    exact .refl _
  | succ t ih =>
    refine ih.trans (.single ⟨sweep_preserves t agree hx hy,
      sweep_preserves (t+1) agree hx hy, t, ?_⟩)
    intro j h
    simp only [sweep,show j < t+1 ↔ j < t by omega]

theorem fiber {F : CNF} {x y : Assignment} {n q : Nat} (small : CNFBelow n F)
    (agree : AgreesBelow n x y) (above : ∀ i, q ≤ i → x i = y i)
    (hx : evalCNF x (chainCNF n F) = true) (hy : evalCNF y (chainCNF n F) = true) :
    Reach (SourceFlip.Step (chainCNF n F)) x y := by
  have both : ∀ c ∈ F, ∀ l ∈ c, x l.var = y l.var :=
    fun c hc l hl => agree _ (small c hc l hl)
  have p := sweep_path both hx hy q
  have r := sweep_path (fun c hc l hl => (both c hc l hl).symm) hy hx q
  have e : sweep y x q = sweep x y q := by
    funext i
    by_cases h : i < q
    · simp [sweep,h,Bool.and_comm]
    · simp [sweep,h,above i (by omega)]
  rw [e] at r
  refine p.trans (Reach.reverse ?_ r)
  rintro a b ⟨ha,hb,i,h⟩
  exact ⟨hb,ha,i,fun j hj => (h j hj).symm⟩

end Bridge.Ladder
