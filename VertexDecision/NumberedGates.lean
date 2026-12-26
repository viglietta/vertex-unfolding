import VertexDecision.GatePass

namespace VertexDecision.Restrict
open VertexDecision.Array RealSystem

variable {V : Type} {m n : ℕ}
local instance rowEq [DecidableEq V] : DecidableEq (Var V m n) := by
  letI a : DecidableEq Aux := inferInstance
  letI b : DecidableEq Tick := inferInstance
  letI q : DecidableEq ((Fin n × Tick) ⊕ (Fin m × Aux)) := inferInstance
  letI r : DecidableEq (Fin (n+1) ⊕ (Fin n × Tick) ⊕ (Fin m × Aux)) := inferInstance
  unfold Var
  infer_instance

variable [DecidableEq V]

def numbered (xs : List V) (a : covers xs) (G : List (Gate V)) (n : ℕ) :=
  numberAll _ (names_cover a G.length n) (compileWith xs G n)

theorem numbered_ok (xs : List V) (a : covers xs) (G : List (Gate V)) (n : ℕ) :
    let t := numbered xs a G n
    t.1 = (List.finRange (compileWith xs G n).length).map (instances xs a G n) ∧
    t.2 ≤ ((names xs G.length n).length+3*(compileWith xs G n).length)^2 := by
  obtain ⟨ok,cost⟩ := numberAll_ok _ (names_cover a G.length n) (compileWith xs G n)
  refine ⟨ok.trans ?_,cost.trans (by nlinarith)⟩
  apply List.ext_getElem
  · simp
  · intro i h g
    simp only [List.getElem_map,List.getElem_finRange]
    rfl

end VertexDecision.Restrict

namespace VertexDecision.Reduction
open RealSystem ETR Circuit

variable {V : Type} [Fintype V] [e : Enumeration V]

def output (G : List (Gate V)) :=
  letI := e.eq
  Restrict.numbered e.names e.full G (RealSystem.budget (Fintype.card V) G.length)

theorem output_ok (G : List (Gate V)) :
    (output G).1 = (List.finRange (translate G).m).map (translate G).equations ∧
    (output G).2 ≤ (translate G).side^2 := by
  letI := e.eq
  exact Restrict.numbered_ok e.names e.full G _

def work (t : Formula V) := (Plan.code t).visits + (output (test t).system).2

theorem work_bound (t : Formula V) :
    work t ≤ (12*mass t)^2+1+(416+295*(12*length t+1))^2 :=
  Nat.add_le_add (Plan.time t) ((output_ok (test t).system).2.trans (Nat.pow_le_pow_left
    (linear_size t) _))

end VertexDecision.Reduction
