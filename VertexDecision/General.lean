import VertexDecision.Renumber
import VertexDecision.Witness
import VertexDecision.SourceCost

namespace VertexDecision.Reduction
open RealSystem ETR Circuit

structure GridInput where
  n : ℕ
  m : ℕ
  equations : Fin m → Array.Equation (Fin n)

def GridInput.side (g : GridInput) : ℕ := g.n + 3*g.m

variable {V : Type} [Fintype V] [e : Enumeration V]

def translate (G : List (Gate V)) : GridInput :=
  letI := e.eq
  ⟨_,_,Restrict.instances e.names e.full G (RealSystem.budget (Fintype.card V) G.length)⟩

theorem translate_iff (G : List (Gate V)) (s : ℝ) (pos : 0 < s) (small : s ≤ 1/10000) :
    (∃ x, Solves G x) ↔ ∃ F, Array.Passed (translate G).equations s (s^4) F := by
  let _ := e.eq
  rw [bounded_iff]
  exact Restrict.instances_iff e.names e.full G _ pos small

theorem translate_size (G : List (Gate V)) :
    (translate G).side ≤ 416 + 295*(Fintype.card V + G.length) := by
  have b := Restrict.instances_size e.names G (RealSystem.budget (Fintype.card V) G.length)
  refine b.trans ?_
  rw [Restrict.sideBound,e.length,RealSystem.budget]
  omega

def generate (t : Formula V) := translate (test t).system

theorem generate_iff (t : Formula V) (s : ℝ) (pos : 0 < s) (small : s ≤ 1/10000) :
    (∃ x, t.eval x) ↔ ∃ F, Array.Passed (generate t).equations s (s^4) F :=
  (reduce t).trans (translate_iff _ _ pos small)

theorem generate_size {l : ℕ} (t : Formula V) (small : bits l t) :
    (generate t).side ≤ 416 + 295*(Fintype.card V + t.size*(6*l+12) + 1) := by
  have h := (Circuit.compile t small).1
  apply (translate_size _).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 295 h) _

theorem equations_iff (t : Formula V) :
    (∃ x, t.eval x) ↔ Array.Satisfiable (generate t).equations :=
  (generate_iff t (1/10000) (by norm_num) le_rfl).trans
    (Array.fixed_scale _ (by norm_num) le_rfl _).symm

end VertexDecision.Reduction
