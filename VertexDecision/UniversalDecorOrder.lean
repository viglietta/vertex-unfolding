import VertexDecision.UniversalDecorPrint

noncomputable section
namespace VertexDecision.Universal.Decor
open Flare Cap Relation
open Trace.Build
open VertexDecision.Array (Equation)
open scoped Classical

variable {F G : Type} {D : Board F} {m n : ℕ} {u : ℤ} {h : 0 < u}
    {Q : Fin n → Equation (Fin m)} {d : ℕ}

open Printer
open Bloom.Search.Binary.Gen Complexity
open VertexDecision.Universal.Lattice.Time.SourceTable (pos)

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 230000

section
variable [Fintype F] [DecidableEq F]

def rankedRole (p : PrintOrder D) (active : F → Bool) (i : Fin p.data.n) :=
  active (p.rank.symm i)

def ordering (p : PrintOrder D) (active : F → Bool) (w : Weld p.data.D) :=
  rankedRole p active (p.data.D.welds.get w).2

theorem order_roles (p : PrintOrder D) (active : F → Bool)
    (op : ∀ q ∈ D.welds, active q.1 ≠ active q.2) (w : Weld p.data.D) :
    rankedRole p active (main (ordering p active) w false) = true ∧
    rankedRole p active (main (ordering p active) w true) = false := by
  have ne : ∀ q ∈ p.data.D.welds, rankedRole p active q.1 ≠ rankedRole p active q.2 := by
    intro q hq
    obtain ⟨i,k,rfl⟩ := List.mem_map.mp hq
    change active (p.rank.symm (p.rank i.1)) ≠ active (p.rank.symm (p.rank i.2))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact op _ (p.weld_eq.mem_iff.mp k)
  have k := ne _ (List.get_mem _ w)
  unfold main ordering
  cases a : rankedRole p active (p.data.D.welds.get w).1 <;>
    cases b : rankedRole p active (p.data.D.welds.get w).2 <;>
    simp only [a,b,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false] at k ⊢
  all_goals simp_all
end

def select (x : Word) : Weld (supply x).D → Bool := ordering (sourceOrder x) active
def powered (x : Word) : Fin (supply x).n → Bool := rankedRole (sourceOrder x) active

theorem selected (x : Word) (w : Weld (supply x).D) :
    powered x (main (select x) w false) = true ∧
    powered x (main (select x) w true) = false :=
  order_roles (sourceOrder x) active opposite w

end VertexDecision.Universal.Decor
