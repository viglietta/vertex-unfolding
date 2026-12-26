import VertexDecision.UniversalRoofTable
import VertexDecision.UniversalTimeMembership

noncomputable section
namespace VertexDecision.Universal.WideTime
open Flare FrameRecover Variants FrameInvariant
open scoped Classical
set_option maxHeartbeats 600000
set_option Elab.async false

structure Tested (x : Binary.Word) (n : ℕ) (task : Prop) : Prop where
  valid : Binary.valid x
  sides : ∀ i, Flags.mass ((Binary.surface x).includes i) ≤ max n 8
  degree : ∀ v, Flags.mass (Rim.byRows (Binary.surface x).includes v) ≤ 25
  tight : ∃ v, Flags.mass (Rim.byRows (Binary.surface x).includes v) = 25
  answer : ∀ policy, Geometric (Binary.surface x) policy ↔ task

theorem tested {P : Instance} {t : Table} {task : Prop} {n : ℕ}
    (present : t.Represents P) (valid : P.smallPlates n)
    (model : ∀ policy, OrdinaryPolicy.Models P policy task) : Tested (Binary.table t) n task := by
  have correct := models_geometric present valid.1 model
  obtain ⟨row,eq,⟨r⟩⟩ := present
  have inc (i j) : t.includes i j ↔ P.uses (r.face i) (r.node j) := by
    rw [← r.uses,Table.includes,Table.atFace row eq]
    simp [Fin.val_inj]
  have adj (x y) : Rim.byRows t.includes x y ↔ P.adj (r.node x) (r.node y) := by
    rw [← Rim.byRows_eq valid.1]
    exact Rim.byRows_resp r.face r.node inc x y
  have degree (x) : Flags.mass (Rim.byRows t.includes x) = Flags.mass (P.adj (r.node x)) :=
    Fintype.card_congr (Equiv.subtypeEquiv r.node (adj x))
  refine ⟨⟨t,rfl,P,⟨row,eq,⟨r⟩⟩,valid.1⟩,?_,?_,?_,?_⟩ <;> rw [Binary.surface_ok]
  · intro i
    have m : Flags.mass (t.includes i) = Flags.mass (P.uses (r.face i)) :=
      Fintype.card_congr (Equiv.subtypeEquiv r.node (inc i))
    exact m.trans_le (valid.2.1 _)
  · exact fun i => (degree i).trans_le (valid.2.2.1 _)
  · obtain ⟨j,k⟩ := valid.2.2.2
    obtain ⟨i,rfl⟩ := r.node.surjective j
    exact ⟨i,(degree i).trans k⟩
  exact correct

open Bloom.Search.Binary.Gen Complexity ConvexUnfolding

theorem round_trip (p : Policy) :
    ∃ (M : Machine) (c k : ℕ), ∀ y : Word, ∃ t tape,
      t ≤ powerBound c k y.length ∧ runInput M t y = some (true,tape) ∧
      (Binary.valid y → tape.output.length ≤ PolicyPrint.outputBound y.length ∧
        (Geometric (Binary.surface y) p ↔ Binary.sat tape.output)) ∧
      (∀ {n task}, Tested y n task → (Binary.sat tape.output ↔ task)) := by
  obtain ⟨M,c,k,r⟩ := VertexMachine.Universal.machine_bound p
  refine ⟨M,c,k,fun y => ?_⟩
  obtain ⟨t,tape,u,v,z⟩ := r y
  refine ⟨t,tape,u,v,z,?_⟩
  intro n task good
  exact (z good.valid).2.symm.trans (good.answer p)

end VertexDecision.Universal.WideTime

