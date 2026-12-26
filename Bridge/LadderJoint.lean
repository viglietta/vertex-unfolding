import Bridge.SourceFlip

namespace Bridge.Ladder
open Complexity SAT ThreeSAT ChainThreeSAT SingleCut SourceFlip

structure Pair (n q : Nat) (x y u v : Assignment) : Prop where
  left : AgreesBelow n x u
  right : AgreesBelow n y v
  highL : ∀ i, q ≤ i → x i = u i
  highR : ∀ i, q ≤ i → y i = v i
  same : ∀ i, n ≤ i → u i = v i

private def vote (x y : Assignment) (c : Clause) : Bool :=
  c.any fun l => evalLiteral x l && evalLiteral y l

private def put (x : Assignment) (n : Nat) (b : Bool) : Assignment :=
  fun i => if i = n then b else x i

private theorem vote_put {x y : Assignment} {c : Clause} {n : Nat}
    (b : Bool) (small : ClauseBelow n c) :
    vote (put x n b) (put y n b) c = vote x y c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have h := ih (fun m hm => small m (by simp [hm]))
    simp only [vote, List.any_cons] at h ⊢
    rw [h]
    simp [evalLiteral,put,Nat.ne_of_lt (small l (by simp))]

private theorem pair_put {n q : Nat} {b : Bool} {x y u v : Assignment}
    (P : Pair (n+1) q (put x n b) (put y n b) u v) (h : n < q) :
    Pair n q x y u v ∧ u n = b ∧ v n = b := by
  have un : u n = b := by rw [← P.left n (by omega)]; simp [put]
  have vn : v n = b := by rw [← P.right n (by omega)]; simp [put]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,un,vn⟩
  · intro i hi
    rw [← P.left i (by omega)]
    simp [put,show i ≠ n by omega]
  · intro i hi
    rw [← P.right i (by omega)]
    simp [put,show i ≠ n by omega]
  · intro i hi
    rw [← P.highL i hi]
    simp [put,show i ≠ n by omega]
  · intro i hi
    rw [← P.highR i hi]
    simp [put,show i ≠ n by omega]
  · intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | e
    · exact un.trans vn.symm
    · exact P.same i e

private theorem pair_link {n : Nat} {x y u : Assignment} {l : Literal} {t : Clause}
    (lt : l.var < n) (agree : AgreesBelow n x u) (good : u n = vote x y (l :: t))
    (next : u (n+1) = vote x y t) :
    evalClause u (implicationClause n l) = true := by
  have e : evalLiteral u l = evalLiteral x l := by simp [evalLiteral, ← agree _ lt]
  have a : vote x y (l :: t) = ((evalLiteral x l && evalLiteral y l) || vote x y t) := rfl
  simp only [implicationClause,evalClause_cons,evalClause_nil,eval_pos,eval_neg,good,next,e,a]
  grind

private theorem vote_symm (x y : Assignment) (c : Clause) : vote x y c = vote y x c := by
  simp only [vote]
  apply List.any_congr
  · rfl
  intro l
  exact Bool.and_comm _ _

private theorem pair_end {n : Nat} {x y : Assignment} {c : Clause}
    (small : ClauseBelow n c) (same : ∀ i, n ≤ i → x i = y i) :
    ∃ u v, Pair n (n+c.length+1) x y u v ∧ u n = vote x y c ∧ v n = vote x y c ∧
      evalCNF u (chainEnd n c) = true ∧ evalCNF v (chainEnd n c) = true := by
  induction c generalizing n x y with
  | nil =>
    refine ⟨put x n false,put y n false,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
    · intro i hi; simp [put,show i ≠ n by omega]
    · intro i hi; simp [put,show i ≠ n by omega]
    · intro i hi; simp [put,show i ≠ n by omega]
    · intro i hi; simp [put,show i ≠ n by omega]
    · intro i hi; simp [put,same i hi]
    all_goals simp [vote,put,chainEnd]
  | cons l t ih =>
    let b := vote x y (l::t)
    have lt := small l (by simp)
    have tail : ClauseBelow n t := fun m hm => small m (by simp [hm])
    have same' : ∀ i, n+1 ≤ i → put x n b i = put y n b i := by
      intro i hi
      simp [put,same i (by omega)]
    obtain ⟨u,v,P,eu,ev,hu,hv⟩ := ih
      (fun m hm => Nat.lt_succ_of_lt (tail m hm)) same'
    rw [vote_put b tail] at eu ev
    obtain ⟨Q,un,vn⟩ := pair_put P (by omega)
    refine ⟨u,v,?_,un,vn,?_,?_⟩
    · rw [show n+(l::t).length+1=n+1+t.length+1 by simp; omega]
      exact Q
    · have link := pair_link lt Q.left un eu
      simp [chainEnd,evalCNF_append,hu,link]
    · have link := pair_link lt Q.right (vn.trans (vote_symm x y (l::t)))
        (ev.trans (vote_symm x y t))
      simp [chainEnd,evalCNF_append,hv,link]

theorem joint {n : Nat} {x y : Assignment} {F : CNF}
    (small : CNFBelow n F) (same : ∀ i, n ≤ i → x i = y i) (common : Common F x y) :
    ∃ u v, Pair n (n+formulaSize F) x y u v ∧
      evalCNF u (chainCNF n F) = true ∧ evalCNF v (chainCNF n F) = true := by
  induction F generalizing n x y with
  | nil =>
    exact ⟨x,y,⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,same⟩,rfl,rfl⟩
  | cons c F ih =>
    have hc := small c (by simp)
    obtain ⟨u,v,P,un,vn,hu,hv⟩ := pair_end hc same
    have yes : vote x y c = true := by
      obtain ⟨l,hl,a,b⟩ := common c (by simp)
      exact List.any_eq_true.mpr ⟨l,hl,by simp [a,b]⟩
    rw [yes] at un vn
    have s : CNFBelow n F := fun d hd => small d (by simp [hd])
    have remaining : Common F u v := by
      intro d hd
      obtain ⟨l,hl,a,b⟩ := common d (by simp [hd])
      refine ⟨l,hl,?_,?_⟩
      · simpa only [evalLiteral, P.left _ (s d hd l hl)] using a
      · simpa only [evalLiteral, P.right _ (s d hd l hl)] using b
    have s' : CNFBelow (n+c.length+1) F := by
      intro d hd l hl
      have := s d hd l hl
      omega
    obtain ⟨r,t,Q,hr,ht⟩ := ih s' (fun i h => P.same i (by omega)) remaining
    refine ⟨r,t,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
    · intro i hi; exact (P.left i hi).trans (Q.left i (by omega))
    · intro i hi; exact (P.right i hi).trans (Q.right i (by omega))
    · intro i hi
      simp only [formulaSize] at hi
      exact (P.highL i (by omega)).trans (Q.highL i (by omega))
    · intro i hi
      simp only [formulaSize] at hi
      exact (P.highR i (by omega)).trans (Q.highR i (by omega))
    · intro i hi
      rcases Nat.lt_or_ge i (n+c.length+1) with h|h
      · rw [← Q.left i h,← Q.right i h,P.same i hi]
      · exact Q.same i h
    · rw [chainCNF,evalCNF_append,hr,Bool.true_and,← evalCNF_agrees (chainClause_below n c hc) Q.left]
      simp [chainClause,evalCNF_append,hu,un]
    · rw [chainCNF,evalCNF_append,ht,Bool.true_and,← evalCNF_agrees (chainClause_below n c hc) Q.right]
      simp [chainClause,evalCNF_append,hv,vn]

end Bridge.Ladder
