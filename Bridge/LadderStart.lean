import Bridge.SourceFlip

namespace Bridge.Ladder
open Complexity SAT ThreeSAT ChainThreeSAT SingleCut SourceFlip

private theorem no_unit (n i : Nat) (c : Clause) : [pos i] ∉ chainEnd n c := by
  induction c generalizing n with
  | nil => simp [chainEnd,pos,neg]
  | cons l c ih => simp [chainEnd,implicationClause,ih]

private theorem starts (n i : Nat) (c : Clause) (F : CNF) :
    [pos i] ∈ chainCNF n (c :: F) ↔
    [pos i] ∈ chainCNF (n+c.length+1) F ∨ i = n := by
  simp only [chainCNF,chainClause,List.mem_append,no_unit]
  simp [pos]

theorem heads_below {n i : Nat} (F : CNF) (hi : i < n) :
    heads (chainCNF n F) i = false := by
  suffices [pos i] ∉ chainCNF n F by simp [heads,this]
  induction F generalizing n with
  | nil => simp [chainCNF]
  | cons c F ih =>
    rw [starts]
    exact fun h => h.elim (ih (by omega)) (by omega)

private theorem absent {n i : Nat} (F : CNF) (hi : i < n) : [pos i] ∉ chainCNF n F := by
  simpa [heads] using heads_below F hi

private theorem tail_clear (n : Nat) (c : Clause) (x : Assignment)
    (hz : ∀ i, n ≤ i → i ≤ n+c.length → x i = false) :
    evalCNF x (chainEnd n c) = true := by
  induction c generalizing n with
  | nil => simp [chainEnd,hz n (by omega) (by omega)]
  | cons l t ih =>
    have h := ih (n+1) (fun i hi hj => hz i (by omega) (by simp; omega))
    simp [chainEnd,evalCNF_append,h,implicationClause,hz n (by omega) (by omega)]

private theorem start_ok {b n : Nat} {F : CNF} (hb : b ≤ n) (small : CNFBelow b F)
    (cold : Cold F) {x : Assignment} (lo : ∀ i, i < b → x i = false)
    (hi : ∀ i, n ≤ i → x i = heads (chainCNF n F) i) :
    evalCNF x (chainCNF n F) = true := by
  induction F generalizing n with
  | nil => rfl
  | cons c F ih =>
    have htail := ih (n := n+c.length+1) (by omega)
      (fun d hd => small d (by simp [hd])) (fun d hd => cold d (by simp [hd])) (by
        intro i h
        rw [hi i (by omega)]
        simp [heads,starts,show i ≠ n by omega])
    rw [chainCNF,evalCNF_append,htail,Bool.true_and]
    have hn : x n = true := by rw [hi n (by omega)]; simp [heads,starts]
    obtain ⟨i,t,rfl⟩ := cold c (by simp)
    have hi' : i < b := small _ (List.mem_cons_self ..) (neg i) (by simp)
    have hc := tail_clear (n+1) t x (by
      intro j hj hk
      rw [hi j (by omega)]
      have hn' := absent F (show j < n+(neg i :: t).length+1 by simp; omega)
      simp only [heads,starts]
      simp only [hn', show j ≠ n by omega,or_self,decide_false])
    simp [chainClause,chainEnd,evalCNF_append,hc,implicationClause,hn,lo i hi']

theorem initial {n : Nat} {F : CNF} (small : CNFBelow n F) (cold : Cold F) :
    evalCNF (heads (chainCNF n F)) (chainCNF n F) = true :=
  start_ok (Nat.le_refl n) small cold (fun _ h => heads_below F h) (fun _ _ => rfl)

end Bridge.Ladder
