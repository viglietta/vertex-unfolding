module

public import ConvexUnfolding.Formula.EmitterClauseSets

/-!
# Exact declared-variable coverage of the actual Cook--Levin emitter
Copyright (c) 2026 Robert D. Barish.
Apache-2.0. The theorem concerns literal emitted clauses even when they are
unsatisfiable. One-hot positive rows contain every rectangular-array variable;
all other clauses stay inside the same array. No semantic equivalence is used
as a substitute for a statement about variable occurrences.
-/

@[expose] public section
namespace ConvexUnfolding.MachineCounting
open Complexity Complexity.SAT ClauseSetBridge

theorem clauseBound_le_of_variables (c : Clause) (n : Nat)
    (h : ∀l∈c, l.var<n) : clauseBound c≤n := by
  induction c with
  | nil => simp [clauseBound]
  | cons l ls ih =>
    have hl := h l (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [clauseBound,Nat.max_le]
    constructor <;> omega

theorem variableBound_le_of_variables (f : CNF) (n : Nat)
    (h : ∀c∈f, ∀l∈c, l.var<n) : variableBound f≤n := by
  induction f with
  | nil => simp [variableBound]
  | cons c cs ih =>
    have hc := clauseBound_le_of_variables c n (h c (by simp))
    have ht := ih (fun d hd => h d (by simp [hd]))
    simp only [variableBound,Nat.max_le]
    exact ⟨hc,ht⟩

theorem SameClauses.variableBound_eq {f g : CNF} (h : SameClauses f g) :
    variableBound f=variableBound g := by
  apply Nat.le_antisymm
  · apply variableBound_le_of_variables
    intro c hc l hl
    exact literal_lt_variableBound ((h c).mp hc) hl
  · apply variableBound_le_of_variables
    intro c hc l hl
    exact literal_lt_variableBound ((h c).mpr hc) hl

theorem positiveClause_contains (variables : List Nat) (i : Nat) (hi : i∈variables) :
    (⟨i,true⟩ : Literal)∈Constraints.positiveClause variables := by
  induction variables with
  | nil => simp at hi
  | cons v vs ih =>
    rcases List.mem_cons.mp hi with rfl|hi
    · simp [Constraints.positiveClause]
    · exact List.mem_cons_of_mem _ (ih hi)

/-- Every one-hot Boolean variable occurs in an actual positive row. -/
theorem cspsat_variable_occurs {m d : Nat} (problem : CSPSAT.Instance m d)
    (i : Nat) (hi : i<m*(d+1)) :
    ∃c∈CSPSAT.encode problem, (⟨i,true⟩ : Literal)∈c := by
  obtain ⟨atom,ha⟩ := atomIndex_surjective hi
  let c := Constraints.positiveClause (CSPSAT.rowVariables d atom.1)
  have hr : CSPSAT.atomIndex atom∈CSPSAT.rowVariables d atom.1 := by
    exact List.mem_map.mpr ⟨atom.2,by simp,rfl⟩
  have hm : c∈CSPSAT.oneHotCNF m d := by
    apply List.mem_flatMap.mpr
    exact ⟨atom.1,by simp,by simp [c,Constraints.exactlyOne]⟩
  exact ⟨c,List.mem_append_left _ hm,positiveClause_contains _ i (ha ▸ hr)⟩

/-- The entire rectangular assignment domain is visible in the actual formula. -/
theorem cspsat_variableBound {m d : Nat} (problem : CSPSAT.Instance m d) :
    variableBound (CSPSAT.encode problem)=m*(d+1) := by
  have hle := variableBound_le_of_variables (CSPSAT.encode problem) (m*(d+1))
    (fun _ hc _ hl => CSPSAT.encode_variables_lt problem hc hl)
  by_cases hz : m*(d+1)=0
  · omega
  · have hi : m*(d+1)-1<m*(d+1) := by omega
    obtain ⟨c,hc,hl⟩ := cspsat_variable_occurs problem _ hi
    have hb := literal_lt_variableBound hc hl
    change m*(d+1)-1<variableBound (CSPSAT.encode problem) at hb
    omega

/-- Exact structural variable coverage of the actual polynomial-time output,
including unsatisfiable computations and unused source inputs. -/
theorem emitted_variableBound (M : Machine) (wc wk rc rk : Nat) (input : Complexity.Word) :
    SAT.variableBound (emittedCNF M wc wk rc rk input)=
      verifierVariables M wc wk rc rk input.length := by
  unfold emittedCNF
  rw [SameClauses.variableBound_eq (ClauseSetBridge.Cook.verifierProgram_same M wc wk rc rk input)]
  unfold CookLevin.compile CookLevin.formula
  rw [cspsat_variableBound]
  exact (verifierVariables_eq M wc wk rc rk input).symm

end ConvexUnfolding.MachineCounting
