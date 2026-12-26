import VertexDecision.Expanded

noncomputable section
namespace VertexDecision
open Flare Cap Lock.Plate
open scoped Classical

variable {U K : Type} [Fintype U] [Fintype K] [Nonempty U]

theorem Kit.entrance (A : Kit U K) (P : A.pins.Ancestry) (v : U) (ne : v ≠ P.root) :
    ∃ i, A.graph.endAt i = v ∧ A.joint i = (P.entry v).2.val ∧
      P.depth (A.graph.endAt i.swap) < P.depth v := by
  have g := P.before v ne
  have neq : P.entry v ≠ P.port v := by
    intro e
    have a := P.host v
    rw [e,P.source] at a
    rw [a] at g
    exact Nat.lt_irrefl _ g
  have a := P.host v
  rw [← P.source] at g
  obtain ⟨k,⟨c,d⟩|⟨c,d⟩⟩ := A.pins.pair _ _ neq (P.joint v)
  · rw [c] at a ⊢
    rw [d] at g
    exact ⟨.inl k,a,rfl,g⟩
  · rw [c] at a ⊢
    rw [d] at g
    exact ⟨.inr k,a,rfl,g⟩

namespace Trace.Build.Skeleton

variable (G : Skeleton U K) {s : ℝ} (h : Tiny s) (P : (G.kit h).pins.Ancestry)
    {u : U} (root : P.root = .inl u)

theorem root_main (u : U) : ∃ P : (G.kit h).pins.Ancestry, P.root = .inl u := by
  obtain ⟨x,e,_⟩ := ((G.kit h).ring (.inl u)).rich 0 0
  exact (G.kit h).pins.ancestry_at ⟨.inl u,x,e⟩

include root

theorem tag_entry (t : Tags G.kind) :
    (P.entry (.inr t)).2.val = 0 ∧ P.depth (.inl t.val.1) < P.depth (.inr t) := by
  have k : Sum.inr t ≠ P.root := by rw [root]; simp
  obtain ⟨i,a,b,c⟩ := (G.kit h).entrance P (.inr t) k
  rcases i with (i|v)|(i|v) <;> try contradiction
  change Sum.inr v = (Sum.inr t : G.Panels) at a
  cases Sum.inr.inj a
  exact ⟨b.symm,c⟩

theorem main_entry (v : U) (ne : Sum.inl v ≠ P.root) :
    ∃ w, (G.kind v).occupied w = true ∧
      (G.kind v).atFlag s w.flag = (P.entry (.inl v)).2.val := by
  obtain ⟨i,a,b,c⟩ := (G.kit h).entrance P (.inl v) ne
  rcases i with (i|t)|(i|t)
  · change Sum.inl (G.graph.left i) = (Sum.inl v : G.Panels) at a
    cases Sum.inl.inj a
    exact ⟨_,(G.paired i).both.1,b⟩
  · change Sum.inl t.val.1 = (Sum.inl v : G.Panels) at a
    cases Sum.inl.inj a
    exact (Nat.lt_asymm c (G.tag_entry h P root t).2).elim
  · change Sum.inl (G.graph.right i) = (Sum.inl v : G.Panels) at a
    cases Sum.inl.inj a
    exact ⟨_,(G.paired i).both.2,b⟩
  · contradiction

end Trace.Build.Skeleton
end VertexDecision
