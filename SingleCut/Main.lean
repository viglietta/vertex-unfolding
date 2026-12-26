import SingleCut.Transfer

namespace SingleCut
open Marked

structure Instance (n : Nat) where
  nodes : List (Node (Fin n))
  start : Fin n → Bool
  marked : Fin n
  legal : valid nodes start

namespace Instance
variable {n : Nat} (I : Instance n)

def canReverse : Prop :=
  ∃ y, Reach (Flip (valid I.nodes)) I.start y ∧ y I.marked ≠ I.start I.marked

def vars (n : Nat) : List (Sum (Fin n) Bool) :=
  .inr false :: .inr true :: (List.finRange n).map Sum.inl

theorem complete (n : Nat) : ∀ i, i ∈ vars n := by
  rintro (a|a)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨a,List.mem_finRange a,rfl⟩))
  · cases a <;> simp [vars]

private theorem noRepeat (xs : List (Fin n)) (nd : xs.Nodup) :
    (xs.map (Sum.inl : Fin n → Sum (Fin n) Bool)).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    exact ⟨by simp [a], ih b⟩

theorem unique (n : Nat) : (vars n).Nodup := by
  simp [vars,List.nodup_cons,noRepeat _ (List.nodup_finRange n)]

def problem : Problem (Sum (Fin n) Bool) where
  variables := vars n
  cnf := gate (formula I.nodes) (I.marked, !(I.start I.marked))
  cover := complete n
  nd := unique n
  width := fun C mem => Nat.le_trans (width_bound _ _ C mem) (by decide)
  nonempty := by
    intro C mem
    obtain ⟨l,hl,_⟩ := (endpoints I.nodes I.marked I.start I.legal).1 C mem
    exact List.length_pos_iff_exists_mem.mpr ⟨l,hl⟩

def initial := pack I.start false false
def final := pack I.start true true

theorem legalInitial : models I.problem.cnf I.initial :=
  (endpoints I.nodes I.marked I.start I.legal).1

theorem legalFinal : models I.problem.cnf I.final :=
  (endpoints I.nodes I.marked I.start I.legal).2.1

variable {m : Nat} {V : Type} (b : Body I.problem V m)

theorem reduction (h : b.Design) (inverse : b.G1) (forward : b.G2) :
    b.valid (b.endpoint I.initial) = true ∧
    b.valid (b.endpoint I.final) = true ∧
    (Reach (Masks.Step b.valid) (b.endpoint I.initial) (b.endpoint I.final) ↔
      I.canReverse) := by
  refine ⟨forward.endpoint_valid I.legalInitial, forward.endpoint_valid I.legalFinal, ?_⟩
  exact (Body.iff_flips h inverse forward I.legalInitial I.legalFinal).trans
    (ncl_iff I.nodes I.marked I.start I.legal)

theorem decision (h : b.Design) (inverse : b.G1) (forward : b.G2) :
    Decision.decidePath b.valid (b.endpoint I.initial) (b.endpoint I.final) = true ↔
      I.canReverse := by
  obtain ⟨start,finish,iff⟩ := I.reduction b h inverse forward
  rw [Decision.decidePath_iff]
  exact ⟨fun r => iff.mp r.2.2,fun ok => ⟨start,finish,iff.mpr ok⟩⟩

end Instance
end SingleCut
