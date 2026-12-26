import VertexDecision.UniversalTimeMembership
import VertexDecision.DecisionClasses

open Complexity VertexDecision VertexDecision.Variants FrameRecover FrameInvariant
namespace VertexMachine.Universal

theorem catalogue :
    Fintype.card Policy = 64 ∧ Fintype.card Classes.Code = 34 ∧
    ∃ print : Classes.Code → Word → Word,
      (∀ i, PolyTime (print i)) ∧
      (∀ i x, Binary.valid x → (print i x).length ≤ PolicyPrint.outputBound x.length) ∧
      ∀ p : Policy, ∀ x, Binary.valid x →
        (Geometric (Binary.surface x) p ↔ Binary.sat (print (Classes.code p) x)) := by
  have k (i : Classes.Code) := bounded (Classes.model i)
  choose f t h using k
  refine ⟨policy_count,Classes.count,f,t,fun i x ok => (h i x ok).1,?_⟩
  intro p x ok
  have s := table_sphere _ (surface_valid ok)
  refine Iff.trans ?_ (h (Classes.code p) x ok).2
  exact ⟨fun ⟨D,d,c,a⟩ => ⟨D,d,c,(Classes.equivalent s p).mpr a⟩,
    fun ⟨D,d,c,a⟩ => ⟨D,d,c,(Classes.equivalent s p).mp a⟩⟩

end VertexMachine.Universal

