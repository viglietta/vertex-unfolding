import Bridge.SimProgram

namespace Bridge.Sim
open Complexity StackTableauEmitter SAT ThreeSAT FiniteRows

theorem onehot_bound {n m d : Nat} (u : NumExpr n) (w : Complexity.Word) (env : Env n)
    (hu : u.eval env = m) :
    CNFBelow (m*(d+1)) ((OneHotEmitter.program d u).emit w env) := by
  intro C hc l hl
  refine CSPSAT.oneHotCNF_variables_lt m d ?_ hl
  ·
    rw [OneHotEmitter.program,ClauseProgram.emit_forDown,hu] at hc
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hc
    let f : Fin m := ⟨i,List.mem_range.mp (List.mem_reverse.mp hi)⟩
    rw [OneHotEmitter.emit_row d f w env] at mem
    exact List.mem_flatMap.mpr ⟨f,List.mem_finRange f,mem⟩

theorem pin_slot {n W : Nat} (M : Machine) (u i : NumExpr n) (w : Complexity.Word) (env : Env n)
    (hu : u.eval env = W) (j : Slot W) (hi : i.eval env = j.val) :
    (pinSlot M u i).emit w env =
      (InitialWord.pin j (CookLevin.initialRow M W w j)).map CSPSAT.forbiddenClause := by
  simp only [CookLevin.initialRow,encode_window]
  rcases slot_cases j with rfl|⟨a,rfl⟩|⟨a,rfl⟩
  · rw [encode_state]
    have h : i.eval env ≤ (NumExpr.const 0).eval env := Nat.le_of_eq hi
    simp only [pinSlot, ClauseProgram.emit,ite_eq_left h]
    exact InitialEmitter.emit_pin _ _ _ w env _ hi
  · rw [encode_left]
    have h : ¬ i.eval env ≤ 0 := by rw [hi]; simp [leftSlot]
    have h' : i.eval env ≤ W := by rw [hi]; exact a.isLt
    simp only [pinSlot, ClauseProgram.emit,NumExpr.eval,ite_eq_right h,hu,ite_eq_left h']
    have e : (Status.running (initial M w)).tape.left.getD a.val .blank = .blank := by
      simp [initial,Status.tape,Tape.ofInput,List.getD]
    rw [e]
    exact InitialEmitter.emit_pin _ _ _ w env _ hi
  · rw [encode_right]
    have h : ¬ i.eval env ≤ 0 := by rw [hi]; simp [rightSlot]
    have h' : ¬ i.eval env ≤ W := by rw [hi]; simp [rightSlot]; omega
    have hidx : i.eval env - (W+1) = a.val := by rw [hi]; unfold rightSlot; simp
    have e : (Status.running (initial M w)).tape.right.getD a.val .blank =
        (w[a.val]?.map Symbol.bit).getD .blank := by simp [initial,Status.tape,Tape.ofInput,List.getD]
    simp only [pinSlot, ClauseProgram.emit,NumExpr.eval,ite_eq_right h,hu,ite_eq_right h',hidx,e]
    cases w[a.val]? with
    | none => exact InitialEmitter.emit_pin _ _ _ w env _ hi
    | some b => cases b <;> exact InitialEmitter.emit_pin _ _ _ w env _ hi

def pins (M : Machine) (u : NumExpr 1) : ClauseProgram 1 :=
  .forDown (cells u) (pinSlot M u.lift (.var 0))

theorem pin_eq {W : Nat} (M : Machine) (u : NumExpr 1) (w : Complexity.Word) (env : Env 1)
    (hu : u.eval env = W) :
    ∀ C, C ∈ (pins M u).emit w env ↔
      C ∈ (CookLevin.pinRow (CookLevin.initialRow M W w)).map CSPSAT.forbiddenClause := by
  have eq : (cells u).eval env = 2*W+1 := by simp [cells, NumExpr.eval, hu]
  intro C
  simp only [pins, ClauseProgram.emit_forDown,eq,CookLevin.pinRow,List.map_flatMap,
    List.mem_flatMap,List.mem_reverse,List.mem_range,List.mem_finRange,true_and]
  constructor
  · rintro ⟨i,hi,h⟩
    refine ⟨⟨i,hi⟩,?_⟩
    rwa [← pin_slot M u.lift (.var 0) w (extend i env)
      ((NumExpr.eval_lift u i env).trans hu) _ rfl]
  · rintro ⟨j,h⟩
    refine ⟨j.val,j.isLt,?_⟩
    rwa [pin_slot M u.lift (.var 0) w (extend j.val env)
      ((NumExpr.eval_lift u j.val env).trans hu) j rfl]

theorem init_bound (M : Machine) (c k : Nat) (w : Complexity.Word) :
    CNFBelow (size M (width c k w)) (initFormula M c k w) := by
  let u := widthExpr c k
  let env := CookLevinEmitter.inputEnv w
  let W := width c k w
  have hu : u.eval env = W := widthExpr_eval c k w
  have eq : (cells u).eval env = 2*W+1 := by simp [cells,NumExpr.eval,hu]
  intro C hc l hl
  change C ∈ (OneHotEmitter.program (M.states+3) (cells u)).emit w env ++
      (pins M u).emit w env at hc
  rcases List.mem_append.mp hc with h|h
  · exact onehot_bound (cells u) w env eq C h l hl
  · have ht := (pin_eq M u w env hu C).mp h
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
    exact CSPSAT.forbiddenClause_variables_lt t hl

theorem init_reads (M : Machine) (c k : Nat) (w : Complexity.Word) (x : Assignment) :
    evalCNF x (initFormula M c k w) = true ↔ Reads (CookLevin.initialRow M (width c k w) w) x := by
  let u := widthExpr c k
  let env := CookLevinEmitter.inputEnv w
  let W := width c k w
  have hu : u.eval env = W := widthExpr_eval c k w
  have eq : (cells u).eval env = 2*W+1 := by simp [cells,NumExpr.eval,hu]
  have ho := OneHotEmitter.program_correct (M.states+3) (cells u) w env
  rw [eq] at ho
  have he : Equivalent (initFormula M c k w)
      (CSPSAT.encode (CookLevin.pinRow (CookLevin.initialRow M W w))) :=
    ho.append (equivalent_of_membership (pin_eq M u w env hu))
  rw [he,read_encode]
  simp only [CookLevin.pinRow_correct]
  constructor
  · rintro ⟨_,h,rfl⟩
    exact h
  · exact fun h => ⟨_,h,rfl⟩

theorem init_sat (M : Machine) (c k : Nat) (w : Complexity.Word) :
    evalCNF (rowAt M (width c k w) w 0) (initFormula M c k w) = true :=
  (init_reads M c k w _).mpr (reads_self _)

end Bridge.Sim
