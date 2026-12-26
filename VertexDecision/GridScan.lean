import VertexDecision.Walk
import VertexDecision.TreeSelect

namespace VertexDecision.Trace
open Relation

variable {S : Set Pt} (r : S) (l : List S)

def adjacent (a b : S) := decide (|a.val.1-b.val.1|+|a.val.2-b.val.2|=(1:ℤ))

def neighbors : Scan.State S Unit := l.flatMap fun a =>
  (l.filter (adjacent a)).map fun b => ⟨a,b,()⟩

theorem neighbors_eq (all : ∀ x, x ∈ l) (a b : S) :
    Scan.linked (neighbors l) a b ↔ step a.val b.val := by
  simp only [Scan.linked,neighbors,List.mem_flatMap,List.mem_map,List.mem_filter,
    adjacent,decide_eq_true_eq,Scan.Arc.mk.injEq,step,all]
  simp

theorem neighbors_size : (neighbors l).length ≤ l.length*l.length := by
  suffices ∀ m : List S, (m.flatMap fun a =>
      (l.filter (adjacent a)).map fun b => Scan.Arc.mk a b ()).length ≤ m.length*l.length from
    this l
  intro m
  induction m with
  | nil => simp
  | cons a m ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul,
      Nat.add_comm (m.length*l.length)]
    exact Nat.add_le_add (List.length_filter_le _ _) ih

def latticeTree := Scan.tree r () (neighbors l) l.length

theorem latticeTree_ok [Fintype S] (h : connected S r.val) (all : ∀ x, x ∈ l) :
    (latticeTree r l).Tree ∧ ∀ e, step ((latticeTree r l).left e).val
      ((latticeTree r l).right e).val := by
  have reach (x : S) : ReflTransGen (Scan.linked (neighbors l)) r x := by
    obtain ⟨p,hp⟩ := x
    induction h.2 p hp with
    | refl => exact .refl
    | tail _ edge ih => exact (ih edge.1).tail ((neighbors_eq l all _ _).mpr edge.2.2)
  have size : Fintype.card S ≤ l.length := by
    have eq : l.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun x =>
      List.mem_toFinset.mpr (all x))
    rw [← Finset.card_univ,← eq]
    exact List.toFinset_card_le _
  exact ⟨Scan.valid r () _ _ reach size,fun e => (neighbors_eq l all _ _).mp
    ⟨_,(Scan.selected r () _ _ reach size e).1⟩⟩

end VertexDecision.Trace
