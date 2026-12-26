import Bridge.TwoRows
import Bridge.SimProgram

namespace Bridge.TwoRows
open Complexity StackTableauEmitter SAT ThreeSAT

private def literal {n : Nat} (a : Literal) : LiteralExpr n :=
  ⟨.const a.var,a.positive⟩

private def raised {n : Nat} (a : LiteralExpr n) : LiteralExpr n :=
  ⟨.add (.const 5) a.index,a.positive⟩

private def guardProgram (g : Clause) {n : Nat} : ClauseProgram n → ClauseProgram n
  | .clause ls => .clause (g.map literal ++ ls.map raised)
  | .seq p q => .seq (guardProgram g p) (guardProgram g q)
  | .forDown bound body => .forDown bound (guardProgram g body)
  | .ifLe a b p q => .ifLe a b (guardProgram g p) (guardProgram g q)
  | .ifInput j p q r => .ifInput j (guardProgram g p) (guardProgram g q) (guardProgram g r)

private theorem guard_ok (g : Clause) {n : Nat} (p : ClauseProgram n)
    (w : Complexity.Word) (env : Env n) :
    (guardProgram g p).emit w env = guarded g (p.emit w env) := by
  induction p with
  | clause ls =>
    simp [guardProgram, guarded, List.map_map, Function.comp_def, literal, raised, shift,
      LiteralExpr.eval, NumExpr.eval]
  | seq p q hp hq => simp [guardProgram,hp,hq,guarded]
  | forDown bound body hb =>
    simp [guardProgram,hb,guarded,List.map_flatMap]
  | ifLe a b p q hp hq =>
    simp only [guardProgram,ClauseProgram.emit]
    split <;> simp only [hp,hq]
  | ifInput j p q r hp hq hr =>
    simp only [guardProgram,ClauseProgram.emit]
    split <;> simp only [hp,hq,hr]

private def controlProgram {n : Nat} : CNF → ClauseProgram n
  | [] => .skip
  | c :: f => .seq (.clause (c.map literal)) (controlProgram f)

private def tieProgram {n : Nat} (g : Clause) (x y : NumExpr n) : ClauseProgram n :=
  .seq (.clause (g.map literal ++ [⟨x,false⟩,⟨y,true⟩]))
    (.clause (g.map literal ++ [⟨y,false⟩,⟨x,true⟩]))

private def locksProgram (s : NumExpr 1) : ClauseProgram 2 :=
  let i : NumExpr 2 := .var 0
  let x : NumExpr 2 := .add (.const 5) i
  let y : NumExpr 2 := .add (.const 5) (.add s.lift i)
  let u : NumExpr 2 := .add (.const 5) (.add (.mul (.const 2) s.lift) i)
  let v : NumExpr 2 := .add (.const 5) (.add (.mul (.const 3) s.lift) i)
  .seq (.seq (tieProgram [neg 1] x u) (tieProgram [neg 2] y v))
    (tieProgram [neg 1,neg 2,neg 4] x y)

private theorem locks_ok (s : NumExpr 1) (w : Complexity.Word) (env : Env 1) (i : Nat) :
    (locksProgram s).emit w (extend i env) = locks (s.eval env) i := by
  simp only [locksProgram, tieProgram, ClauseProgram.emit_seq, ClauseProgram.emit_clause,
    List.map_append, List.map_cons,List.map_nil, literal, LiteralExpr.eval, NumExpr.eval,
    NumExpr.eval_lift,extend_zero,locks,tie,neg,pos]
  rfl

def systemProgram (M : Machine) (c k : Nat) : ClauseProgram 1 :=
  let s := Sim.sizeExpr M c k
  .seq (.seq (.seq (controlProgram controls) (.forDown s (locksProgram s)))
      (guardProgram [neg 1,pos 3] (Sim.initProgram M c k)))
    (guardProgram [neg 1,neg 2,pos 4] (Sim.program M c k))

theorem system_emit (M : Machine) (c k : Nat) (w : Complexity.Word) :
    (systemProgram M c k).emit w (CookLevinEmitter.inputEnv w) =
      system (Sim.size M (Sim.width c k w)) (Sim.initFormula M c k w) (Sim.formula M c k w) := by
  have h : (controlProgram controls).emit w (CookLevinEmitter.inputEnv w) = controls := rfl
  simp only [systemProgram,ClauseProgram.emit_seq,ClauseProgram.emit_forDown,h,
    locks_ok,Sim.sizeExpr_eval,guard_ok,system,Sim.initFormula,Sim.formula]

theorem system_poly (M : Machine) (c k : Nat) :
    PolyTime (fun w => SAT.encode
      (system (Sim.size M (Sim.width c k w)) (Sim.initFormula M c k w) (Sim.formula M c k w))) := by
  simp only [← system_emit]
  exact polyTime_emitter (systemProgram M c k)

end Bridge.TwoRows
