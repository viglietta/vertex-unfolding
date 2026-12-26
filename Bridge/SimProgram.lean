import Bridge.SimAtoms
import Bridge.Space
import Complexity.CookLevinEmitter
import Complexity.StackTableauMachineBounds

namespace Bridge.Sim
open Complexity StackTableauEmitter SAT ThreeSAT

def size (M : Machine) (W : Nat) := (2*W+1)*(M.states+4)
def width (c k : Nat) (w : Complexity.Word) := powerBound c k w.length + 1

def sizeExpr (M : Machine) (c k : Nat) : NumExpr 1 :=
  .mul (.add (.mul (.const 2) (.add (CookLevinEmitter.boundExpr c k) (.const 1))) (.const 1))
    (.const (M.states+4))

def widthExpr (c k : Nat) : NumExpr 1 := .add (CookLevinEmitter.boundExpr c k) (.const 1)

@[simp] theorem widthExpr_eval (c k : Nat) (w : Complexity.Word) :
    (widthExpr c k).eval (CookLevinEmitter.inputEnv w) = width c k w := by
  change (CookLevinEmitter.boundExpr c k).eval _ + 1 = _
  rw [CookLevinEmitter.eval_boundExpr]
  rfl

@[simp] theorem sizeExpr_eval (M : Machine) (c k : Nat) (w : Complexity.Word) :
    (sizeExpr M c k).eval (CookLevinEmitter.inputEnv w) = size M (width c k w) := by
  change (2*(widthExpr c k).eval (CookLevinEmitter.inputEnv w)+1)*(M.states+4) = _
  rw [widthExpr_eval]
  rfl

def cells {n : Nat} (u : NumExpr n) : NumExpr n := .add (.mul (.const 2) u) (.const 1)

def programAt (M : Machine) (u : NumExpr 1) : ClauseProgram 1 :=
  .seq (OneHotEmitter.program (M.states+3) (.mul (.const 2) (cells u)))
    (TransitionEmitter.rowProgram M u (.const 0))

def pinSlot {n : Nat} (M : Machine) (u i : NumExpr n) : ClauseProgram n :=
  let pin := InitialEmitter.pin M i
  let blank := pin (FiniteRows.symbolValue M .blank)
  .ifLe i (.const 0) (pin (FiniteRows.stateValue M M.start))
    (.ifLe i u blank (.ifInput (.sub i (.add u (.const 1))) blank
      (pin (FiniteRows.symbolValue M (.bit false)))
      (pin (FiniteRows.symbolValue M (.bit true)))))

def initProgramAt (M : Machine) (u : NumExpr 1) : ClauseProgram 1 :=
  .seq (OneHotEmitter.program (M.states+3) (cells u))
    (.forDown (cells u) (pinSlot M u.lift (.var 0)))

def program (M : Machine) (c k : Nat) := programAt M (widthExpr c k)
def initProgram (M : Machine) (c k : Nat) := initProgramAt M (widthExpr c k)
def formula (M : Machine) (c k : Nat) (w : Complexity.Word) :=
  (program M c k).emit w (CookLevinEmitter.inputEnv w)
def initFormula (M : Machine) (c k : Nat) (w : Complexity.Word) :=
  (initProgram M c k).emit w (CookLevinEmitter.inputEnv w)

theorem formula_poly (M : Machine) (c k : Nat) :
    PolyTime (fun w => SAT.encode (formula M c k w)) :=
  polyTime_emitter (program M c k)

theorem init_poly (M : Machine) (c k : Nat) :
    PolyTime (fun w => SAT.encode (initFormula M c k w)) :=
  polyTime_emitter (initProgram M c k)

def rowAt (M : Machine) (W : Nat) (w : Complexity.Word) (t : Nat) : Assignment :=
  CSPSAT.assignmentOf (FiniteRows.encode M W (boundedRun M W t w))

def eventual (M : Machine) (W : Nat) (x : Assignment) : Prop :=
  x 1 = true ∨ ∃ (hw : 0 < W) (r : FiniteRows.Row M W), Reads r x ∧
    ∃ t, Tableau.iterate (CookLevin.transitionSystem M W hw) t r (FiniteRows.stateSlot W)
      = FiniteRows.decisionValue M true

theorem one_lt_size (M : Machine) (W : Nat) : 1 < size M W := by
  have h := Nat.mul_le_mul_right (M.states + 4) (show 1 ≤ 2*W+1 by omega)
  rw [Nat.one_mul] at h
  unfold size
  omega

end Bridge.Sim
