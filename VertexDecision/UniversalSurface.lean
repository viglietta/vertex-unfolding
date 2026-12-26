import VertexDecision.UniversalMount
import VertexDecision.UniversalWritePolicy
import VertexDecision.TrimPlateFormula

noncomputable section
namespace VertexDecision.Universal
open Flare Cap Cap.Pins FrameRecover Variants Relation
open scoped Classical

def Initial (P : Instance) : Prop :=
  ∃ (d : Frame P.F P.N) (E : Direction P.uses P.adj)
    (T : StrictTree.Tree P.F) (v : P.F → P.N), ∃ s z, Faithful E d ∧
    UniversalWrite.Ready (ETR.spatial ∘ P.coord) P.uses d T v s z ∧ UniversalWrite.Order T v d

theorem Initial.all {P : Instance} (good : P.valid) (h : Initial P)
    (p : Policy) {D : Direction P.uses P.adj} {f : Frame P.F P.N} (faith : Faithful D f) :
    Unfolds p f (ETR.spatial ∘ P.coord) P.uses := by
  obtain ⟨d,E,T,v,s,z,c,ready,order⟩ := h
  exact FrameInvariant.change_frame good c faith p (ready.unfolds order good.distinct p)

variable {F U K R : Type} [Fintype F] [Fintype U] [Fintype K] [Fintype R]
    {D : Board F} {A : Pins U K R} {P : A.Ancestry} {C : R → Tilt.P2} {w : U → ℝ}
    {k : ℝ} {m b l n : ℕ} {root : F}

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000

theorem Mount.surface (mount : Mount D A (Tilt.real2 ∘ C) k m)
    (small : D.Small l) (arity : ∀ i, (D.corners i).length ≤ b)
    (conn : ∀ i, ReflTransGen D.adj root i) (length : D.limit b l ≤ m+3)
    (plates : Prototype P C w) (sides : ∀ u, Flags.mass (A.plates.uses u) ≤ n) :
    ∃ (S : Instance) (e : U ↪ S.F), S.plated n ∧
      Fintype.card S.F + Fintype.card S.N + 6141 = 17601 * Fintype.card R ∧
      S.preserves e ∧ (S.selection e → ∃ M, D.rigid M) ∧
      (S.unfolds → ∃ M, D.rigid M) ∧
      (((∃ M, D.rigid M) → Initial S) →
         ∀ policy, OrdinaryPolicy.Models S policy (∃ M, D.rigid M)) := by
  obtain ⟨_,_,up,metric⟩ := plates.space
  obtain ⟨S,e,valid,count,read,keep⟩ := up.selected metric sides
  have partial_read : S.selection e → ∃ M, D.rigid M :=
    fun q => mount.extract small arity conn length (read.mp q)
  have sound : S.unfolds → ∃ M, D.rigid M := by
    rintro ⟨x,h⟩
    obtain ⟨y,g,_⟩ := keep x h
    exact partial_read ⟨y,g⟩
  refine ⟨S,e,valid,count,keep,partial_read,sound,?_⟩
  intro build policy
  refine ⟨OrdinaryPolicy.has_frame valid.1,?_⟩
  intro G f faith
  exact ⟨fun ok => (build ok).all valid.1 policy faith,fun ⟨x,h,_⟩ => sound ⟨x,h⟩⟩

end VertexDecision.Universal
