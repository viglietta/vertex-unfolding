module

public import ConvexUnfolding.Formula.CountingForcedVariable

/-!
# A parsimonious compiler from arbitrary finite CNF

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Every nonempty clause is compiled to a fresh OR-gate chain and a final unit
assertion. An empty clause remains empty. Gates express full equivalences,
so a source assignment has exactly one satisfying extension precisely when
it satisfies the original formula. The explicit finite-solution bijection is
composed with the existing balanced indexed-subset bijection.

Unlike the optimization in the earlier Python compiler, this direct compiler
also processes two- and three-literal clauses. No serialized runtime or
geometric counting theorem is asserted here.
-/

@[expose] public section

namespace ConvexUnfolding.CountingCNF

open Complexity.SAT ConvexUnfolding.SATEncoding ConvexUnfolding.SATWeights
  ConvexUnfolding.CountingSource

/-- Literal complementation, with no new variable. -/
def negate (l : Literal) : Literal := ⟨l.var,!l.positive⟩

/-- The three clauses expressing the full equivalence `z ↔ (l ∨ r)`. -/
def orGate (z : Nat) (l r : Literal) : CNF :=
  [[negate l,⟨z,true⟩],[negate r,⟨z,true⟩],[l,r,⟨z,false⟩]]

/-- All variables in a literal list belong to the declared finite prefix. -/
def ClauseBelow (n : Nat) (c : Clause) : Prop := ∀l∈c, l.var<n

/-- Two assignments agree on the declared prefix, including unused variables. -/
def AgreeBefore (n : Nat) (a b : Assignment) : Prop := ∀i, i<n → a i=b i

/-- The finite-assignment convention used by the actual solution type. -/
def FalseAbove (n : Nat) (a : Assignment) : Prop := ∀i, n≤i → a i=false

/-- Assign one newly allocated variable without changing other indices. -/
def assign (a : Assignment) (n : Nat) (v : Bool) : Assignment :=
  fun i => if i=n then v else a i

theorem eval_negate (a : Assignment) (l : Literal) :
    evalLiteral a (negate l)= !(evalLiteral a l) := by
  cases l with
  | mk v p => cases p <;> simp [negate,evalLiteral]

/-- A satisfying gate forces its output uniquely, in both truth directions. -/
theorem orGate_correct (a : Assignment) (z : Nat) (l r : Literal) :
    evalCNF a (orGate z l r)=true ↔ a z=(evalLiteral a l || evalLiteral a r) := by
  simp only [orGate,evalCNF_cons,evalCNF_nil,evalClause_cons,evalClause_nil,
    eval_negate,evalLiteral_positive,evalLiteral_negative]
  cases a z <;> cases evalLiteral a l <;> cases evalLiteral a r <;> decide

theorem orGate_three (z : Nat) (l r : Literal) : IsThreeCNF (orGate z l r) := by
  intro c hc
  simp only [orGate,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> simp

theorem orGate_below (n : Nat) (l r : Literal) (hl : l.var<n) (hr : r.var<n) :
    Covers (List.range (n+1)) (orGate n l r) := by
  intro c hc k hk
  simp only [orGate,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  all_goals rcases hk with rfl | rfl | rfl
  all_goals simp [negate,List.mem_range] <;> omega

theorem evalLiteral_agree (n : Nat) (a b : Assignment) (l : Literal)
    (hl : l.var<n) (hab : AgreeBefore n a b) : evalLiteral a l=evalLiteral b l := by
  simp only [evalLiteral,hab l.var hl]

theorem evalClause_agree (n : Nat) (a b : Assignment) (c : Clause)
    (hc : ClauseBelow n c) (hab : AgreeBefore n a b) : evalClause a c=evalClause b c := by
  apply evalClause_congr_on_variables
  intro l hl
  exact hab l.var (hc l hl)

theorem assign_before (a : Assignment) (n : Nat) (v : Bool) :
    AgreeBefore n (assign a n v) a := by
  intro i hi
  simp [assign,Nat.ne_of_lt hi]

theorem assign_at (a : Assignment) (n : Nat) (v : Bool) : assign a n v n=v := by
  simp [assign]

theorem assign_finite (a : Assignment) (n : Nat) (v : Bool) (ha : FalseAbove n a) :
    FalseAbove (n+1) (assign a n v) := by
  intro i hi
  have hn : i≠n := by omega
  simp [assign,hn,ha i (by omega)]

theorem agree_mono (n m : Nat) (a b : Assignment) (hm : n≤m) (h : AgreeBefore m a b) :
    AgreeBefore n a b := fun i hi => h i (by omega)

theorem agree_trans (n : Nat) (a b c : Assignment)
    (hab : AgreeBefore n a b) (hbc : AgreeBefore n b c) : AgreeBefore n a c :=
  fun i hi => (hab i hi).trans (hbc i hi)

theorem below_mono (n m : Nat) (c : Clause) (hn : n≤m) (hc : ClauseBelow n c) :
    ClauseBelow m c := by
  intro l hl
  have := hc l hl
  omega

/-- A fresh OR chain. The terminal accumulated literal is asserted true. -/
def chain (n : Nat) (left : Literal) : Clause → CNF
  | [] => [[left]]
  | right::rest => orGate n left right ++ chain (n+1) ⟨n,true⟩ rest

/-- The deterministic truth propagation through a fresh OR chain. -/
def extendChain (n : Nat) (left : Literal) : Clause → Assignment → Assignment
  | [],a => a
  | right::rest,a =>
      extendChain (n+1) ⟨n,true⟩ rest
        (assign a n (evalLiteral a left || evalLiteral a right))

theorem extendChain_before (n : Nat) (left : Literal) (rest : Clause) (a : Assignment) :
    AgreeBefore n (extendChain n left rest a) a := by
  induction rest generalizing n left a with
  | nil => intro i hi; rfl
  | cons right rest ih =>
    exact agree_trans n _ _ _ (agree_mono n (n+1) _ _ (by omega) (ih _ _ _))
      (assign_before a n _)

theorem extendChain_finite (n : Nat) (left : Literal) (rest : Clause) (a : Assignment)
    (ha : FalseAbove n a) : FalseAbove (n+rest.length) (extendChain n left rest a) := by
  induction rest generalizing n left a with
  | nil => simpa [extendChain] using ha
  | cons right rest ih =>
    have h := ih (n+1) ⟨n,true⟩ (assign a n (evalLiteral a left || evalLiteral a right))
      (assign_finite a n _ ha)
    simpa [extendChain,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem chain_three (n : Nat) (left : Literal) (rest : Clause) :
    IsThreeCNF (chain n left rest) := by
  induction rest generalizing n left with
  | nil =>
    intro c hc
    have h : c=[left] := by simpa [chain] using hc
    simp [h]
  | cons right rest ih =>
    intro c hc
    rcases List.mem_append.mp hc with hg | ht
    · exact orGate_three n left right c hg
    · exact ih (n+1) ⟨n,true⟩ c ht

theorem chain_covers (n : Nat) (left : Literal) (rest : Clause)
    (hl : left.var<n) (hr : ClauseBelow n rest) :
    Covers (List.range (n+rest.length)) (chain n left rest) := by
  induction rest generalizing n left with
  | nil =>
    intro c hc l hmem
    have hc' : c=[left] := by simpa [chain] using hc
    have hl' : l=left := by simpa [hc'] using hmem
    simp [hl',List.mem_range,hl]
  | cons right rest ih =>
    have hright : right.var<n := hr right (by simp)
    have hrest : ClauseBelow (n+1) rest := by
      intro l hl'
      have := hr l (by simp [hl'])
      omega
    have htail := ih (n+1) ⟨n,true⟩ (by simp) hrest
    intro c hc l hmem
    rcases List.mem_append.mp hc with hg | ht
    · have hb := List.mem_range.mp (orGate_below n left right hl hright c hg l hmem)
      apply List.mem_range.mpr
      simp only [List.length_cons]
      omega
    · have hb := List.mem_range.mp (htail c ht l hmem)
      apply List.mem_range.mpr
      simp only [List.length_cons]
      omega

/-- Exact truth preservation under the computed auxiliary assignment. -/
theorem chain_eval_extension (n : Nat) (left : Literal) (rest : Clause) (a : Assignment)
    (hl : left.var<n) (hr : ClauseBelow n rest) :
    evalCNF (extendChain n left rest a) (chain n left rest)=evalClause a (left::rest) := by
  induction rest generalizing n left a with
  | nil => simp [extendChain,chain]
  | cons right rest ih =>
    have hright : right.var<n := hr right (by simp)
    have hrest : ClauseBelow n rest := by
      intro l hm
      exact hr l (by simp [hm])
    let v := evalLiteral a left || evalLiteral a right
    let a' := assign a n v
    let b := extendChain (n+1) ⟨n,true⟩ rest a'
    have hba : AgreeBefore (n+1) b a' := extendChain_before _ _ _ _
    have hla : evalLiteral a' left=evalLiteral a left :=
      evalLiteral_agree n a' a left hl (assign_before a n v)
    have hra : evalLiteral a' right=evalLiteral a right :=
      evalLiteral_agree n a' a right hright (assign_before a n v)
    have hgate : evalCNF b (orGate n left right)=true := by
      apply (orGate_correct b n left right).mpr
      rw [evalLiteral_agree (n+1) b a' left (by omega) hba,
        evalLiteral_agree (n+1) b a' right (by omega) hba,hla,hra,hba n (by omega)]
      exact assign_at a n v
    have ht := ih (n+1) ⟨n,true⟩ a' (by simp) (below_mono n (n+1) rest (by omega) hrest)
    have her : evalClause a' rest=evalClause a rest :=
      evalClause_agree n a' a rest hrest (assign_before a n v)
    change evalCNF b (orGate n left right ++ chain (n+1) ⟨n,true⟩ rest)=_
    rw [evalCNF_append,hgate,Bool.true_and,ht]
    simp only [evalClause_cons,evalLiteral_positive,her,a',assign,ite_true]
    change (v || evalClause a rest)=(evalLiteral a left || (evalLiteral a right || evalClause a rest))
    simp [v,Bool.or_assoc]

/-- Every satisfying assignment has exactly the computed values on all
new chain variables. Later variables are deliberately left unrestricted. -/
theorem chain_unique_prefix (n : Nat) (left : Literal) (rest : Clause) (a b : Assignment)
    (hl : left.var<n) (hr : ClauseBelow n rest) (hab : AgreeBefore n b a)
    (hsat : evalCNF b (chain n left rest)=true) :
    AgreeBefore (n+rest.length) b (extendChain n left rest a) := by
  induction rest generalizing n left a with
  | nil => simpa [extendChain] using hab
  | cons right rest ih =>
    have hright : right.var<n := hr right (by simp)
    have hrest : ClauseBelow (n+1) rest := by
      intro l hm
      have := hr l (by simp [hm])
      omega
    obtain ⟨hg,ht⟩ := Bool.and_eq_true_iff.mp ((evalCNF_append b _ _).symm.trans hsat)
    have hz := (orGate_correct b n left right).mp hg
    rw [evalLiteral_agree n b a left hl hab,evalLiteral_agree n b a right hright hab] at hz
    let v := evalLiteral a left || evalLiteral a right
    let a' := assign a n v
    have hab' : AgreeBefore (n+1) b a' := by
      intro i hi
      by_cases he : i=n
      · subst i
        simpa [a',assign,v] using hz
      · have hi' : i<n := by omega
        simpa [a',assign,he] using hab i hi'
    have hh := ih (n+1) ⟨n,true⟩ a' (by simp) hrest hab' ht
    simpa [extendChain,a',v,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

/-- Number of fresh variables used by one clause. -/
def clauseAux (c : Clause) : Nat := c.length-1

/-- Compile an empty clause literally, and every other clause to a chain. -/
def compileClause (n : Nat) : Clause → CNF
  | [] => [[]]
  | left::rest => chain n left rest

/-- Compute exactly the auxiliary values allocated for one clause. -/
def extendClause (n : Nat) : Clause → Assignment → Assignment
  | [],a => a
  | left::rest,a => extendChain n left rest a

theorem compileClause_three (n : Nat) (c : Clause) : IsThreeCNF (compileClause n c) := by
  cases c with
  | nil =>
    intro d hd
    have h : d=[] := by simpa [compileClause] using hd
    simp [h]
  | cons left rest => exact chain_three n left rest

theorem compileClause_covers (n : Nat) (c : Clause) (hc : ClauseBelow n c) :
    Covers (List.range (n+clauseAux c)) (compileClause n c) := by
  cases c with
  | nil =>
    intro d hd l hl
    have h : d=[] := by simpa [compileClause] using hd
    simp [h] at hl
  | cons left rest =>
    have hl : left.var<n := hc left (by simp)
    have hr : ClauseBelow n rest := by intro l hm; exact hc l (by simp [hm])
    simpa [compileClause,clauseAux] using chain_covers n left rest hl hr

theorem extendClause_before (n : Nat) (c : Clause) (a : Assignment) :
    AgreeBefore n (extendClause n c a) a := by
  cases c with
  | nil => intro i hi; rfl
  | cons left rest => exact extendChain_before n left rest a

theorem extendClause_finite (n : Nat) (c : Clause) (a : Assignment) (ha : FalseAbove n a) :
    FalseAbove (n+clauseAux c) (extendClause n c a) := by
  cases c with
  | nil => simpa [extendClause,clauseAux] using ha
  | cons left rest => simpa [extendClause,clauseAux] using extendChain_finite n left rest a ha

theorem compileClause_eval_extension (n : Nat) (c : Clause) (a : Assignment)
    (hc : ClauseBelow n c) :
    evalCNF (extendClause n c a) (compileClause n c)=evalClause a c := by
  cases c with
  | nil => simp [extendClause,compileClause]
  | cons left rest =>
    exact chain_eval_extension n left rest a (hc left (by simp))
      (by intro l hm; exact hc l (by simp [hm]))

theorem compileClause_unique_prefix (n : Nat) (c : Clause) (a b : Assignment)
    (hc : ClauseBelow n c) (hab : AgreeBefore n b a)
    (hsat : evalCNF b (compileClause n c)=true) :
    AgreeBefore (n+clauseAux c) b (extendClause n c a) := by
  cases c with
  | nil => simpa [clauseAux,extendClause] using hab
  | cons left rest =>
    simpa [clauseAux,extendClause] using chain_unique_prefix n left rest a b
      (hc left (by simp)) (by intro l hm; exact hc l (by simp [hm])) hab hsat

/-- Total number of actual newly allocated OR outputs. -/
def auxiliaryCount : CNF → Nat
  | [] => 0
  | c::f => clauseAux c+auxiliaryCount f

/-- Direct fresh-variable compiler from arbitrary CNF to at-most-three CNF. -/
def compile (n : Nat) : CNF → CNF
  | [] => []
  | c::f => compileClause n c ++ compile (n+clauseAux c) f

/-- Deterministic extension of a source assignment, in allocation order. -/
def extend (n : Nat) : CNF → Assignment → Assignment
  | [],a => a
  | c::f,a => extend (n+clauseAux c) f (extendClause n c a)

theorem covers_mono (n m : Nat) (f : CNF) (hm : n≤m) (hc : Covers (List.range n) f) :
    Covers (List.range m) f := by
  intro c hcf l hl
  have hi := List.mem_range.mp (hc c hcf l hl)
  apply List.mem_range.mpr
  omega

theorem compile_three (n : Nat) (f : CNF) : IsThreeCNF (compile n f) := by
  induction f generalizing n with
  | nil => intro c hc; simp [compile] at hc
  | cons c f ih =>
    intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact compileClause_three n c d h
    · exact ih (n+clauseAux c) d h

theorem compile_covers (n : Nat) (f : CNF) (hc : Covers (List.range n) f) :
    Covers (List.range (n+auxiliaryCount f)) (compile n f) := by
  induction f generalizing n with
  | nil => intro c hcf; simp [compile] at hcf
  | cons c f ih =>
    have hhead : ClauseBelow n c := by
      intro l hl
      exact List.mem_range.mp (hc c (by simp) l hl)
    have htail : Covers (List.range n) f := by
      intro d hd l hl
      exact hc d (by simp [hd]) l hl
    have htail' := ih (n+clauseAux c) (covers_mono n (n+clauseAux c) f (by omega) htail)
    intro d hd l hl
    rcases List.mem_append.mp hd with h | h
    · have hi := List.mem_range.mp (compileClause_covers n c hhead d h l hl)
      apply List.mem_range.mpr
      simp only [auxiliaryCount]
      omega
    · have hi := List.mem_range.mp (htail' d h l hl)
      apply List.mem_range.mpr
      simp only [auxiliaryCount]
      omega

theorem extend_before (n : Nat) (f : CNF) (a : Assignment) :
    AgreeBefore n (extend n f a) a := by
  induction f generalizing n a with
  | nil => intro i hi; rfl
  | cons c f ih =>
    exact agree_trans n _ _ _ (agree_mono n (n+clauseAux c) _ _ (by omega) (ih _ _))
      (extendClause_before n c a)

theorem extend_finite (n : Nat) (f : CNF) (a : Assignment) (ha : FalseAbove n a) :
    FalseAbove (n+auxiliaryCount f) (extend n f a) := by
  induction f generalizing n a with
  | nil => simpa [extend,auxiliaryCount] using ha
  | cons c f ih =>
    have h := ih (n+clauseAux c) (extendClause n c a) (extendClause_finite n c a ha)
    simpa [extend,auxiliaryCount,Nat.add_assoc] using h

/-- The computed extension preserves the truth value of the full source CNF. -/
theorem compile_eval_extension (n : Nat) (f : CNF) (a : Assignment)
    (hc : Covers (List.range n) f) :
    evalCNF (extend n f a) (compile n f)=evalCNF a f := by
  induction f generalizing n a with
  | nil => rfl
  | cons c f ih =>
    have hhead : ClauseBelow n c := by
      intro l hl
      exact List.mem_range.mp (hc c (by simp) l hl)
    have htail : Covers (List.range n) f := by
      intro d hd l hl
      exact hc d (by simp [hd]) l hl
    have htail' := covers_mono n (n+clauseAux c) f (by omega) htail
    let a' := extendClause n c a
    let b := extend (n+clauseAux c) f a'
    have hbe : evalCNF b (compileClause n c)=evalCNF a' (compileClause n c) := by
      apply evalCNF_congr_on_variables (List.range (n+clauseAux c)) (compileClause n c)
        (compileClause_covers n c hhead)
      intro i hi
      exact extend_before (n+clauseAux c) f a' i (List.mem_range.mp hi)
    have hfe : evalCNF a' f=evalCNF a f := by
      apply evalCNF_congr_on_variables (List.range n) f htail
      intro i hi
      exact extendClause_before n c a i (List.mem_range.mp hi)
    change evalCNF b (compileClause n c ++ compile (n+clauseAux c) f)=_
    rw [evalCNF_append,hbe,compileClause_eval_extension n c a hhead,
      ih (n+clauseAux c) a' htail',hfe,evalCNF_cons]

/-- Every satisfying target assignment is forced on the entire declared
target variable prefix by its restriction to the source variables. -/
theorem compile_unique_prefix (n : Nat) (f : CNF) (a b : Assignment)
    (hc : Covers (List.range n) f) (hab : AgreeBefore n b a)
    (hsat : evalCNF b (compile n f)=true) :
    AgreeBefore (n+auxiliaryCount f) b (extend n f a) := by
  induction f generalizing n a with
  | nil => simpa [extend,auxiliaryCount] using hab
  | cons c f ih =>
    have hhead : ClauseBelow n c := by
      intro l hl
      exact List.mem_range.mp (hc c (by simp) l hl)
    have htail : Covers (List.range n) f := by
      intro d hd l hl
      exact hc d (by simp [hd]) l hl
    obtain ⟨hg,ht⟩ := Bool.and_eq_true_iff.mp ((evalCNF_append b _ _).symm.trans hsat)
    have hprefix := compileClause_unique_prefix n c a b hhead hab hg
    have hh := ih (n+clauseAux c) (extendClause n c a)
      (covers_mono n (n+clauseAux c) f (by omega) htail) hprefix ht
    simpa [extend,auxiliaryCount,Nat.add_assoc] using hh

/-- Among finite target assignments extending a fixed finite source assignment,
satisfaction is exactly source satisfaction together with equality to the
one explicitly computed extension. No multiplicity hypothesis is assumed. -/
theorem finite_extension_characterization (n : Nat) (f : CNF) (a b : Assignment)
    (hc : Covers (List.range n) f) (ha : FalseAbove n a)
    (hb : FalseAbove (n+auxiliaryCount f) b) (hab : AgreeBefore n b a) :
    evalCNF b (compile n f)=true ↔ evalCNF a f=true ∧ b=extend n f a := by
  constructor
  · intro hs
    have hp := compile_unique_prefix n f a b hc hab hs
    have he : b=extend n f a := by
      funext i
      by_cases hi : i<n+auxiliaryCount f
      · exact hp i hi
      · have hge : n+auxiliaryCount f≤i := by omega
        rw [hb i hge,extend_finite n f a ha i hge]
    refine ⟨?_,he⟩
    rw [he,compile_eval_extension n f a hc] at hs
    exact hs
  · intro ⟨hs,he⟩
    rw [he,compile_eval_extension n f a hc]
    exact hs

/-- Existence and uniqueness, including unsatisfiable sources, are both
consequences of the explicit extension characterization. -/
theorem source_iff_unique_extension (n : Nat) (f : CNF) (a : Assignment)
    (hc : Covers (List.range n) f) (ha : FalseAbove n a) :
    evalCNF a f=true ↔ ∃b : Assignment,
      FalseAbove (n+auxiliaryCount f) b ∧ AgreeBefore n b a ∧
      evalCNF b (compile n f)=true ∧
      (∀c, FalseAbove (n+auxiliaryCount f) c → AgreeBefore n c a →
        evalCNF c (compile n f)=true → c=b) := by
  constructor
  · intro hs
    refine ⟨extend n f a,extend_finite n f a ha,extend_before n f a,?_,?_⟩
    · rw [compile_eval_extension n f a hc]
      exact hs
    · intro c hc' hca hsat
      exact ((finite_extension_characterization n f a c hc ha hc' hca).mp hsat).2
  · intro ⟨b,hb,hba,hs,_⟩
    exact ((finite_extension_characterization n f a b hc ha hb hba).mp hs).1

/-- An explicit finite-assignment bijection for arbitrary CNF, including
empty formulas, empty clauses, repeated literals and unused declared variables. -/
def finite_cnf_three_bijection (n : Nat) (f : CNF) (hc : Covers (List.range n) f) :
    SolutionBijection (FiniteSatSolution n f)
      (FiniteSatSolution (n+auxiliaryCount f) (compile n f)) := by
  let forward : FiniteSatSolution n f → FiniteSatSolution (n+auxiliaryCount f) (compile n f) :=
    fun a => ⟨extend n f a.val,extend_finite n f a.val a.property.1,
      (compile_eval_extension n f a.val hc).trans a.property.2⟩
  have hback : ∀b : FiniteSatSolution (n+auxiliaryCount f) (compile n f),
      evalCNF (truncateAssignment n b.val) f=true ∧
      b.val=extend n f (truncateAssignment n b.val) := by
    intro b
    apply (finite_extension_characterization n f (truncateAssignment n b.val) b.val hc
      (by intro i hi; simp [FalseAbove,truncateAssignment,Nat.not_lt.mpr hi]) b.property.1
      (by intro i hi; simp [truncateAssignment,hi])).mp
    exact b.property.2
  let backward : FiniteSatSolution (n+auxiliaryCount f) (compile n f) → FiniteSatSolution n f :=
    fun b => ⟨truncateAssignment n b.val,
      (by intro i hi; simp [truncateAssignment,Nat.not_lt.mpr hi]),(hback b).1⟩
  refine ⟨forward,backward,?_,?_⟩
  · intro a
    apply Subtype.ext
    funext i
    by_cases hi : i<n
    · simpa [backward,forward,truncateAssignment,hi] using extend_before n f a.val i hi
    · have hge : n≤i := by omega
      simp [backward,truncateAssignment,hi,a.property.1 i hge]
  · intro b
    apply Subtype.ext
    exact (hback b).2.symm

/-- Full finite CNF-SAT is bijective with actual balanced indexed-subset
solutions after the uniquely forced padding variable and the proved scalar
weight encoding. This is an actual two-sided solution map, not a counting
identity supplied as a premise. -/
theorem finite_cnf_balanced_bijection_all_cases (n : Nat) (f : CNF)
    (hc : Covers (List.range n) f) :
    Nonempty (SolutionBijection (FiniteSatSolution n f)
      (IndexedSubsetSolution
        (correctedWeights (List.range (n+auxiliaryCount f+1))
          (forceVariable (n+auxiliaryCount f) (compile n f)))
        (target (List.range (n+auxiliaryCount f+1))
          (forceVariable (n+auxiliaryCount f) (compile n f))))) := by
  obtain ⟨bc⟩ := finite_three_sat_balanced_bijection_all_cases (n+auxiliaryCount f)
    (compile n f) (compile_three n f) (compile_covers n f hc)
  exact ⟨(finite_cnf_three_bijection n f hc).comp bc⟩

/-- Each gate contributes precisely three clauses, and the chain ends in one unit. -/
theorem chain_length (n : Nat) (left : Literal) (rest : Clause) :
    (chain n left rest).length=3*rest.length+1 := by
  induction rest generalizing n left with
  | nil => simp [chain]
  | cons right rest ih =>
    simp only [chain,List.length_append,orGate,List.length_cons,List.length_nil,ih]
    omega

theorem compileClause_length (n : Nat) (c : Clause) :
    (compileClause n c).length=3*clauseAux c+1 := by
  cases c with
  | nil => simp [compileClause,clauseAux]
  | cons left rest => simpa [compileClause,clauseAux] using chain_length n left rest

/-- Exact linear output size before the one forced padding clause. -/
theorem compile_length (n : Nat) (f : CNF) :
    (compile n f).length=f.length+3*auxiliaryCount f := by
  induction f generalizing n with
  | nil => simp [compile,auxiliaryCount]
  | cons c f ih =>
    simp only [compile,List.length_append,compileClause_length,ih,List.length_cons,auxiliaryCount]
    omega

/-- The total source literal count, without any bound on source clause width. -/
def literalCount (f : CNF) : Nat := (f.map List.length).sum

theorem auxiliaryCount_le_literals (f : CNF) : auxiliaryCount f≤literalCount f := by
  induction f with
  | nil => simp [auxiliaryCount,literalCount]
  | cons c f ih =>
    simp only [auxiliaryCount,literalCount,List.map_cons,List.sum_cons,clauseAux] at *
    omega

/-- The exact formula used by the final all-cases balanced constructor. -/
def paddedCompile (n : Nat) (f : CNF) : CNF :=
  forceVariable (n+auxiliaryCount f) (compile n f)

/-- The source range, fresh gate outputs, and one uniquely forced variable. -/
def targetVariables (n : Nat) (f : CNF) : Nat := n+auxiliaryCount f+1

/-- The actual indexed positive weight list produced from arbitrary CNF. -/
def balancedWeights (n : Nat) (f : CNF) : List Nat :=
  correctedWeights (List.range (targetVariables n f)) (paddedCompile n f)

/-- The actual target of the balanced indexed-subset instance. -/
def balancedTarget (n : Nat) (f : CNF) : Nat :=
  target (List.range (targetVariables n f)) (paddedCompile n f)

theorem paddedCompile_length (n : Nat) (f : CNF) :
    (paddedCompile n f).length=f.length+3*auxiliaryCount f+1 := by
  simp [paddedCompile,forceVariable,compile_length]

theorem balancedWeights_length (n : Nat) (f : CNF) :
    (balancedWeights n f).length=2*(n+f.length+4*auxiliaryCount f+2)+1 := by
  rw [balancedWeights,correctedWeights_length,paddedCompile_length]
  simp only [List.length_range,targetVariables]
  omega

/-- All positive/balanced size premises needed by the weighted geometric
constructor are proved for the actual full-CNF output. -/
theorem balancedWeights_contract (n : Nat) (f : CNF) (hc : Covers (List.range n) f) :
    3≤(balancedWeights n f).length ∧ (∀w∈balancedWeights n f, 0<w) ∧
    (balancedWeights n f).sum=3*balancedTarget n f ∧
    0<balancedTarget n f ∧ balancedTarget n f<4^(balancedWeights n f).length := by
  exact correctedWeights_contract _ List.nodup_range _
    (forceVariable_three _ _ (compile_three n f))
    (forceVariable_covers _ _ (compile_covers n f hc)) (forceVariable_nonempty _ _)

/-- The same complete source bijection with the named executable output pair. -/
theorem full_cnf_balanced_bijection (n : Nat) (f : CNF) (hc : Covers (List.range n) f) :
    Nonempty (SolutionBijection (FiniteSatSolution n f)
      (IndexedSubsetSolution (balancedWeights n f) (balancedTarget n f))) :=
  finite_cnf_balanced_bijection_all_cases n f hc

/-- A repeated/signed long clause used to bind the literal compiler ordering. -/
def bindingFormula : CNF := [[⟨0,true⟩,⟨1,false⟩,⟨0,true⟩,⟨2,true⟩]]

/-- Kernel-checked exact output, including the final forced padding variable. -/
theorem compile_binding_exact : paddedCompile 3 bindingFormula =
    [[⟨0,false⟩,⟨3,true⟩],[⟨1,true⟩,⟨3,true⟩],
     [⟨0,true⟩,⟨1,false⟩,⟨3,false⟩],
     [⟨3,false⟩,⟨4,true⟩],[⟨0,false⟩,⟨4,true⟩],
     [⟨3,true⟩,⟨0,true⟩,⟨4,false⟩],
     [⟨4,false⟩,⟨5,true⟩],[⟨2,false⟩,⟨5,true⟩],
     [⟨4,true⟩,⟨2,true⟩,⟨5,false⟩],[⟨5,true⟩],[⟨6,true⟩]] := by
  decide +kernel

/-- Kernel-checked deterministic extension of the same concrete source. -/
theorem extension_binding_exact :
    (List.range 7).map (extendForced 6 (extend 3 bindingFormula (fun i => decide (i=0))))=
      [true,false,false,true,true,true,true] := by
  decide +kernel

/-- The truly empty source retains each declared source assignment and adds
only the unique padding variable. -/
theorem empty_formula_binding : targetVariables 2 []=3 ∧ paddedCompile 2 []=[[⟨2,true⟩]] := by
  decide +kernel

/-- An empty source clause remains contradictory after compilation and padding. -/
theorem empty_clause_binding : paddedCompile 0 [[]]=[[],[⟨0,true⟩]] ∧
    evalCNF (fun _ => true) (paddedCompile 0 [[]])=false := by
  decide +kernel

end ConvexUnfolding.CountingCNF
