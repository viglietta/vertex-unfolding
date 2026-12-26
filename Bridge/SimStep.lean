import Bridge.SimInitial

namespace Bridge.Sim
open Complexity SAT CSPSAT StackTableauEmitter ThreeSAT

theorem transition_bound {n W : Nat} (M : Machine) (u time : NumExpr n)
    (w : Complexity.Word) (env : Env n) (hw : 0 < W) (hu : u.eval env = W)
    (ht : time.eval env = 0) :
    CNFBelow (2*size M W) ((TransitionEmitter.rowProgram M u time).emit w env) := by
  have bound {m : Nat} (v t : NumExpr m) (e : Env m)
      (hv : v.eval e = W) (htime : t.eval e = 0)
      (cell : MachineEmitter.Cell m) (actual : FiniteRows.Cell W)
      (h : cell.Realizes e actual) :
      CNFBelow (2*size M W) ((MachineEmitter.transitionProgram M v t cell).emit w e) := by
    rw [MachineEmitter.emit_transitionProgram M v t w e hw hv (0 : Fin 1) htime cell actual h]
    intro C hc l hl
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
    rw [size, ← Nat.mul_assoc]
    exact forbiddenClause_variables_lt a hl
  intro C hc
  simp only [TransitionEmitter.rowProgram,ClauseProgram.emit_seq,ClauseProgram.emit_forDown,
    hu,List.mem_append,List.mem_flatMap,List.mem_reverse,List.mem_range] at hc
  rcases hc with h|⟨i,hi,h⟩|⟨i,hi,h⟩
  · exact bound u time env hu ht .state .state trivial _ h
  · exact bound u.lift time.lift (extend i env)
      ((NumExpr.eval_lift u i env).trans hu) ((NumExpr.eval_lift time i env).trans ht)
      (.left (.var 0)) (.left ⟨i,hi⟩) rfl _ h
  · exact bound u.lift time.lift (extend i env)
      ((NumExpr.eval_lift u i env).trans hu) ((NumExpr.eval_lift time i env).trans ht)
      (.right (.var 0)) (.right ⟨i,hi⟩) rfl _ h

theorem formula_bound (M : Machine) (c k : Nat) (w : Complexity.Word) :
    CNFBelow (2*size M (width c k w)) (formula M c k w) := by
  let u := widthExpr c k
  let env := CookLevinEmitter.inputEnv w
  let W := width c k w
  have hu : u.eval env = W := widthExpr_eval c k w
  have eq : (NumExpr.mul (.const 2) (cells u)).eval env = 2*(2*W+1) := by
    simp [cells,NumExpr.eval,hu]
  intro C hc
  rw [formula,program,programAt,ClauseProgram.emit_seq] at hc
  rcases List.mem_append.mp hc with h|h
  · rw [size, ← Nat.mul_assoc]
    exact onehot_bound _ w env eq C h
  · exact transition_bound M u (.const 0) w env (Nat.succ_pos _) hu rfl C h

theorem read_two {m d : Nat} (v : Valuation ((1+1)*(m+1)) d) (x : Assignment) :
    Reads v x ↔ Reads (Tableau.rowAt v 0) x ∧
      Reads (Tableau.rowAt v 1) (fun i => x ((m+1)*(d+1) + i)) := by
  have ra (j : Fin (m+1)) (b : Fin (d+1)) :
      atomIndex (Tableau.cell (0 : Fin 2) j,b) = atomIndex (j,b) := by
    simp [atomIndex,Tableau.cell]
  have rb (j : Fin (m+1)) (b : Fin (d+1)) :
      atomIndex (Tableau.cell (1 : Fin 2) j,b) = (m+1)*(d+1) + atomIndex (j,b) := by
    simp [atomIndex,Tableau.cell,Nat.add_mul,Nat.add_assoc]
  constructor
  · intro hl
    constructor
    · intro j b
      rw [← ra j b]
      exact hl _ _
    · intro j b
      dsimp only
      rw [← rb j b]
      exact hl _ _
  · rintro ⟨a,b⟩ i j
    by_cases hi : i.val < m+1
    · let r : Fin (m+1) := ⟨i.val,hi⟩
      have e : i = Tableau.cell (0 : Fin 2) r := Fin.ext (by simp [Tableau.cell,r])
      rw [e,ra]
      exact a r j
    · let r : Fin (m+1) := ⟨i.val-(m+1),by omega⟩
      have e : i = Tableau.cell (1 : Fin 2) r := Fin.ext (by simp [Tableau.cell,r]; omega)
      rw [e,rb]
      exact b r j

theorem step_reads (M : Machine) (c k : Nat) (w : Complexity.Word) (x : Assignment) :
    evalCNF x (formula M c k w) = true ↔
    ∃ r : FiniteRows.Row M (width c k w), Reads r x ∧
      Reads (Tableau.next (CookLevin.transitionSystem M (width c k w) (Nat.succ_pos _)) r)
        (fun i => x (size M (width c k w)+i)) := by
  let u := widthExpr c k
  let env := CookLevinEmitter.inputEnv w
  let W := width c k w
  have hu : u.eval env = W := widthExpr_eval c k w
  have hw : 0 < W := Nat.succ_pos _
  have eq : (NumExpr.mul (.const 2) (cells u)).eval env = 2*(2*W+1) := by
    simp [cells,NumExpr.eval,hu]
  have ho := OneHotEmitter.program_correct (M.states+3) (.mul (.const 2) (cells u)) w env
  rw [eq] at ho
  have ht := TransitionEmitter.emit_rowProgram M u (.const 0) w env hw hu (0 : Fin 1) rfl
  let sys := CookLevin.transitionSystem M W hw
  have he : Equivalent (formula M c k w)
      (CSPSAT.encode (Tableau.transitionRow sys 1 0)) :=
    ho.append ht
  rw [he,read_encode]
  constructor
  · rintro ⟨v,hv,good⟩
    obtain ⟨a,b⟩ := (read_two v x).mp hv
    have h : Tableau.rowAt v 1 = Tableau.next sys (Tableau.rowAt v 0) :=
      (Tableau.transitionRow_correct sys 1 v 0).mp good
    rw [h] at b
    exact ⟨_,a,b⟩
  · rintro ⟨r,a,b⟩
    let v := Tableau.historyOf sys 1 r
    refine ⟨v,(read_two v x).mpr ?_,(Tableau.transitionRow_correct sys 1 v 0).mpr ?_⟩
    · unfold v
      rw [Tableau.historyOf_row,Tableau.historyOf_row]
      exact ⟨a,b⟩
    · unfold v
      rw [Tableau.historyOf_row,Tableau.historyOf_row]
      rfl

end Bridge.Sim
