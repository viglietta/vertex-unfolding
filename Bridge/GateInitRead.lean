import Bridge.GateInit

namespace Bridge.GateInit
open Complexity ConvexUnfolding SectionE.RegisteredPairMaps

def atDone (b : Bool) (z : Word) := [decide (secondWord z = done b (firstWord z))]

theorem atDone_poly (b : Bool) : PolyTime (atDone b) :=
  eq_poly secondWord_polyTime (polyTime_comp (g:=done b) (done_poly b) firstWord_polyTime)

theorem atDone_pair (b : Bool) (w v : Word) :
    atDone b (pairWords w v) = [decide (Execution.readAnswer w v = some b)] := by
  rw [atDone,secondWord_pair,firstWord_pair]
  congr 1
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,Execution.readAnswer,Controller.halt_iff]
  rfl

def read (z : Word) : Word :=
  if (atDone true z).headD false then [true]
  else if (atDone false z).headD false then [false]
  else []

theorem read_poly : PolyTime read :=
  cond_poly (atDone_poly true) (const_poly _)
    (cond_poly (atDone_poly false) (const_poly _) (const_poly _))

theorem read_pair (w v : Word) :
    read (pairWords w v) = (Execution.readAnswer w v).toList := by
  rw [read,atDone_pair,atDone_pair]
  cases Execution.readAnswer w v with
  | none => rfl
  | some b => cases b <;> rfl

theorem read_done (w v : Word) (b : Bool) :
    read (pairWords w v) = [b] ↔ Execution.readAnswer w v = some b := by
  rw [read_pair]
  cases Execution.readAnswer w v <;> simp

theorem read_pending (w v : Word) :
    read (pairWords w v) = [] ↔ Execution.readAnswer w v = none := by
  rw [read_pair]
  cases Execution.readAnswer w v <;> simp

end Bridge.GateInit
