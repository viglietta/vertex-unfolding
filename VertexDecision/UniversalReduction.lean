import VertexDecision.UniversalDecode
import VertexDecision.UniversalSurface

noncomputable section
namespace VertexDecision.Universal
open Flare Cap Cap.Pins FrameRecover Variants Relation
open scoped Classical

variable {F U K R : Type} [Fintype F] [Fintype U] [Fintype K] [Fintype R]
    {D : Board F} {A : Pins U K R} {P : A.Ancestry} {C : R → Tilt.P2} {w : U → ℝ}
    {k s d : ℝ} {m b l n : ℕ} {root : F}
    {V : Type} [Fintype V] [RealSystem.Enumeration V] {t : ETR.Formula V}

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000

theorem Circuit.surface (system : Circuit D d s (Reduction.generate t).equations)
    (mount : Mount D A (Tilt.real2 ∘ C) k m)
    (small : D.Small l) (arity : ∀ i, (D.corners i).length ≤ b)
    (conn : ∀ i, ReflTransGen D.adj root i) (length : D.limit b l ≤ m+3)
    (plates : Prototype P C w) (sides : ∀ u, Flags.mass (A.plates.uses u) ≤ n) :
    ∃ (S : Instance) (e : U ↪ S.F), S.plated n ∧
      Fintype.card S.F + Fintype.card S.N + 6141 = 17601 * Fintype.card R ∧
      S.preserves e ∧ (S.selection e → ∃ x, t.eval x) ∧
      (S.unfolds → ∃ x, t.eval x) ∧
      (((∃ x, t.eval x) → Initial S) →
         ∀ policy, OrdinaryPolicy.Models S policy (∃ x, t.eval x)) := by
  obtain ⟨S,e,ok,size,keep,part,all,_⟩ := mount.surface small arity conn length plates sides
  have read : (∃ M, D.rigid M) → ∃ x, t.eval x := by
    rintro ⟨_,h⟩
    exact system.source h
  refine ⟨S,e,ok,size,keep,read ∘ part,read ∘ all,?_⟩
  intro init policy
  refine ⟨OrdinaryPolicy.has_frame ok.1,?_⟩
  intro G f faith
  exact ⟨fun w => (init w).all ok.1 policy faith,fun ⟨x,h,_⟩ => read (all ⟨x,h⟩)⟩

end VertexDecision.Universal
