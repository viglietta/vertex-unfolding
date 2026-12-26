module

public import ConvexUnfolding.Formula.ParsimoniousVerifier

/-!
# Literal clause-set preservation of the registered emitter
Copyright (c) 2026 Robert D. Barish.
Apache-2.0. The emitter itself is unchanged.
The lower-level exact emission identities are reused, including all input
branches. No satisfiability hypothesis is used.
-/

@[expose] public section
namespace ConvexUnfolding.MachineCounting.ClauseSetBridge
open Complexity StackTableauEmitter

/-- Equal actual clause sets; stronger than pointwise truth equivalence. -/
def SameClauses (f g : SAT.CNF) : Prop := ∀c, c∈f ↔ c∈g

theorem SameClauses.refl (f : SAT.CNF) : SameClauses f f := fun _ => Iff.rfl

theorem SameClauses.trans {f g h : SAT.CNF} (hfg : SameClauses f g)
    (hgh : SameClauses g h) : SameClauses f h := fun c => (hfg c).trans (hgh c)

theorem SameClauses.append {f g h k : SAT.CNF} (hfg : SameClauses f g)
    (hhk : SameClauses h k) : SameClauses (f++h) (g++k) := by
  intro c
  simp only [List.mem_append]
  exact or_congr (hfg c) (hhk c)

theorem same_flatMap_finRange {m : Nat} (left : Nat → SAT.CNF)
    (right : Fin m → SAT.CNF) (h : ∀i : Fin m, SameClauses (left i.val) (right i)) :
    SameClauses ((List.range m).reverse.flatMap left) ((List.finRange m).flatMap right) := by
  intro c
  simp only [List.mem_flatMap,List.mem_reverse,List.mem_range,List.mem_finRange,true_and]
  constructor
  · rintro ⟨i,hi,hc⟩
    exact ⟨⟨i,hi⟩,(h ⟨i,hi⟩ c).mp hc⟩
  · rintro ⟨i,hi⟩
    exact ⟨i.val,i.isLt,(h i c).mpr hi⟩

theorem same_cell_partition (width : Nat) (f : FiniteRows.Slot width → SAT.CNF) :
    SameClauses (f (FiniteRows.stateSlot width) ++
      (List.finRange width).flatMap (fun i => f (FiniteRows.leftSlot width i)) ++
      (List.finRange width).flatMap (fun i => f (FiniteRows.rightSlot width i)))
      ((List.finRange (2*width+1)).flatMap f) := by
  intro clause
  simp only [List.mem_append,List.mem_flatMap,List.mem_finRange,true_and]
  constructor
  · rintro ((h|⟨i,hi⟩)|⟨i,hi⟩)
    · exact ⟨FiniteRows.stateSlot width,h⟩
    · exact ⟨FiniteRows.leftSlot width i,hi⟩
    · exact ⟨FiniteRows.rightSlot width i,hi⟩
  · rintro ⟨slot,h⟩
    rcases FiniteRows.slot_cases slot with rfl|⟨i,rfl⟩|⟨i,rfl⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨i,h⟩)
    · exact Or.inr ⟨i,h⟩

namespace OneHot
open Complexity.OneHotEmitter
theorem program_same {n : Nat} (d : Nat) (cells : NumExpr n) (input : SAT.Word) (env : Env n) :
    SameClauses ((program d cells).emit input env) (CSPSAT.oneHotCNF (cells.eval env) d) := by
  simp only [program, ClauseProgram.emit_forDown, CSPSAT.oneHotCNF]
  apply same_flatMap_finRange
  intro cell
  rw [emit_row]
  exact SameClauses.refl _


end OneHot

namespace Initial
open Complexity.InitialEmitter
theorem program_same {n : Nat} (M : Machine) (width inputLength bound : NumExpr n)
    (input : Word) (env : Env n) (hN : inputLength.eval env = input.length)
    (fit : (CookLevin.verifierPrefix input).length + bound.eval env ≤ width.eval env) :
    SameClauses ((program M width inputLength bound).emit input env)
      ((InitialWord.problem M (width.eval env) (CookLevin.verifierPrefix input)
        (bound.eval env) fit).map CSPSAT.forbiddenClause) := by
  simp only [program, ClauseProgram.emit, InitialWord.problem, List.map_append,
    List.map_flatMap]
  apply SameClauses.append
  · apply SameClauses.append
    · apply SameClauses.append
      · rw [emit_pin M 0 (FiniteRows.stateValue M M.start) input env
          (FiniteRows.stateSlot (width.eval env)) rfl]
        exact SameClauses.refl _
      · apply same_flatMap_finRange
        intro j
        have h := emit_pin M ((NumExpr.var 0 : NumExpr (n + 1)) + 1)
          (FiniteRows.symbolValue M .blank) input (extend j.val env)
          (FiniteRows.leftSlot (width.eval env) j) rfl
        rw [h]
        exact SameClauses.refl _
    · apply same_flatMap_finRange
      intro j
      have h := emit_rightCell M width.lift inputLength.lift bound.lift (.var 0)
        input (extend j.val env) j
        (NumExpr.eval_lift width j.val env)
        ((NumExpr.eval_lift inputLength j.val env).trans hN) rfl
      simp only [NumExpr.eval_lift] at h
      rw [h]
      exact SameClauses.refl _
  · apply same_flatMap_finRange
    intro j
    have fit' : (CookLevin.verifierPrefix input).length +
        bound.lift.eval (extend j.val env) ≤ width.eval env := by simpa using fit
    have h := emit_blankCell M width.lift inputLength.lift bound.lift (.var 0)
      input (extend j.val env) j
      (NumExpr.eval_lift width j.val env)
      ((NumExpr.eval_lift inputLength j.val env).trans hN) rfl fit'
    simp only [NumExpr.eval_lift] at h
    rw [h]
    exact SameClauses.refl _


end Initial

namespace Transition
open Complexity.TransitionEmitter
theorem row_same {n W T : Nat} (M : Machine) (width time : NumExpr n)
    (input : SAT.Word) (env : Env n) (hw : 0 < W) (hwidth : width.eval env = W)
    (t : Fin T) (htime : time.eval env = t.val) :
    SameClauses ((rowProgram M width time).emit input env)
      ((Tableau.transitionRow (FiniteRows.transitionTree M W hw) T t).map
        CSPSAT.forbiddenClause) := by
  let f : FiniteRows.Slot W → SAT.CNF := fun slot =>
    (((FiniteRows.transitionTree M W hw slot).mapVars (Tableau.cell t.castSucc)).encode
      (Tableau.cell t.succ slot)).map CSPSAT.forbiddenClause
  have hcell {m : Nat} (width time : NumExpr m) (env : Env m)
      (hwidth : width.eval env = W) (htime : time.eval env = t.val)
      (cell : MachineEmitter.Cell m) (actual : FiniteRows.Cell W)
      (h : cell.Realizes env actual) :
      (MachineEmitter.transitionProgram M width time cell).emit input env =
        f actual.slot := by
    simpa only [f, FiniteRows.transitionTree, FiniteRows.coordinate_slot] using
      MachineEmitter.emit_transitionProgram M width time input env hw hwidth t htime
        cell actual h
  have hstate : SameClauses
      ((MachineEmitter.transitionProgram M width time .state).emit input env)
      (f (FiniteRows.stateSlot W)) := by
    rw [hcell width time env hwidth htime .state .state trivial]
    exact SameClauses.refl _
  have hleft : SameClauses
      ((ClauseProgram.forDown width
        (MachineEmitter.transitionProgram M width.lift time.lift (.left (.var 0)))).emit
          input env)
      ((List.finRange W).flatMap (fun i => f (FiniteRows.leftSlot W i))) := by
    rw [ClauseProgram.emit_forDown, hwidth]
    apply same_flatMap_finRange
    intro i
    rw [hcell width.lift time.lift (extend i.val env)
      ((NumExpr.eval_lift width i.val env).trans hwidth)
      ((NumExpr.eval_lift time i.val env).trans htime) (.left (.var 0)) (.left i) rfl]
    exact SameClauses.refl _
  have hright : SameClauses
      ((ClauseProgram.forDown width
        (MachineEmitter.transitionProgram M width.lift time.lift (.right (.var 0)))).emit
          input env)
      ((List.finRange W).flatMap (fun i => f (FiniteRows.rightSlot W i))) := by
    rw [ClauseProgram.emit_forDown, hwidth]
    apply same_flatMap_finRange
    intro i
    rw [hcell width.lift time.lift (extend i.val env)
      ((NumExpr.eval_lift width i.val env).trans hwidth)
      ((NumExpr.eval_lift time i.val env).trans htime) (.right (.var 0)) (.right i) rfl]
    exact SameClauses.refl _
  have hrows := hstate.append (hleft.append hright)
  have hpartition := same_cell_partition W f
  simp only [rowProgram, ClauseProgram.emit_seq]
  apply hrows.trans
  simpa only [Tableau.transitionRow, List.map_flatMap, List.append_assoc, f] using hpartition

theorem program_same {n W T : Nat} (M : Machine) (width steps : NumExpr n)
    (input : SAT.Word) (env : Env n) (hw : 0 < W)
    (hwidth : width.eval env = W) (hsteps : steps.eval env = T) :
    SameClauses ((program M width steps).emit input env)
      ((Tableau.transitions (FiniteRows.transitionTree M W hw) T).map
        CSPSAT.forbiddenClause) := by
  simp only [program, ClauseProgram.emit_forDown, hsteps, Tableau.transitions,
    List.map_flatMap]
  apply same_flatMap_finRange
  intro t
  exact row_same M width.lift (.var 0) input (extend t.val env) hw
    ((NumExpr.eval_lift width t.val env).trans hwidth) t rfl


end Transition

namespace Cook
open Complexity.CookLevinEmitter
theorem program_same {n : Nat} (M : Machine)
    (width inputLength bound steps : NumExpr n) (input : Word) (env : Env n)
    (hN : inputLength.eval env = input.length) (hw : 0 < width.eval env)
    (fit : (CookLevin.verifierPrefix input).length + bound.eval env ≤ width.eval env) :
    SameClauses ((program M width inputLength bound steps).emit input env)
      (CookLevin.formula M (width.eval env) (steps.eval env) hw
        (CookLevin.verifierPrefix input) (bound.eval env) fit) := by
  have ho := OneHot.program_same (M.states + 3)
    ((steps + 1) * (2 * width + 1)) input env
  have hi := Initial.program_same M width inputLength bound input env hN fit
  have ht := Transition.program_same M width steps input env hw rfl rfl
  have hf : SameClauses ((FinalEmitter.program M width steps).emit input env)
      ((Tableau.mapInstance (Tableau.cell (Fin.last (steps.eval env)))
        (CookLevin.accepting M (width.eval env))).map CSPSAT.forbiddenClause) := by
    rw [FinalEmitter.program_correct]
    exact SameClauses.refl _
  simpa only [program, ClauseProgram.emit_seq, NumExpr.eval, CookLevin.formula,
    CSPSAT.encode, Tableau.problem, List.map_append, forbiddenClauses_mapInstance_zero,
    CookLevin.transitionSystem] using ho.append (hi.append (ht.append hf))

theorem verifierProgram_same (M : Machine) (wc wk rc rk : Nat) (input : Word) :
    SameClauses ((verifierProgram M wc wk rc rk).emit input (inputEnv input))
      (CookLevin.compile M (powerBound rc rk input.length) (CookLevin.verifierPrefix input)
        (powerBound wc wk input.length)) := by
  have hw : 0 < (widthExpr wc wk rc rk).eval (inputEnv input) := by
    rw [eval_widthExpr]
    unfold CookLevin.windowWidth
    omega
  have hfit : (CookLevin.verifierPrefix input).length +
      (boundExpr wc wk).eval (inputEnv input) ≤ (widthExpr wc wk rc rk).eval (inputEnv input) := by
    simp only [eval_widthExpr, eval_boundExpr, inputEnv, CookLevin.windowWidth]
    omega
  have h := program_same M (widthExpr wc wk rc rk) (.var 0) (boundExpr wc wk)
    (boundExpr rc rk) input (inputEnv input) rfl hw hfit
  simpa only [verifierProgram, eval_widthExpr, eval_boundExpr, inputEnv, CookLevin.compile] using h


end Cook
end ConvexUnfolding.MachineCounting.ClauseSetBridge
