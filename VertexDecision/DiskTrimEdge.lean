import VertexDecision.DiskTrimDegree
import VertexDecision.DiskTrimConvex

noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection Flare
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000

variable {V T P B U : Type} {r : T}
    (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) (chart : Chart P sel)
    [Fintype P] [Fintype T]
    (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
    (g : UnitDisk P sel → Fin 3)

def trimEdge (x y : TrimV V P B sel) :=
  (∃ a b, L.coreEdge special sel order C count a b ∧ Sum.inl a = x ∧ Sum.inl b = y) ∨
    ∃ d i j, Trim.edge (g d) i j ∧ trimPoint sel chart d i = x ∧ trimPoint sel chart d j = y

local notation "E26" => L.trimEdge special sel order chart C count g
local notation "U26" => L.trimUses special sel order chart C count g

theorem trim_core (x : CoreV V P B sel) (f : CoreF U P sel) :
    U26 (.inl f) (.inl x) ↔ L.coreUses special sel order C count f x := Iff.rfl

theorem trim_at (d : UnitDisk P sel) (p : Trim.Panel) (i : Trim.Pt) :
    U26 (.inr (d,p)) (trimPoint sel chart d i) ↔ Trim.has (g d) p i := by
  refine ⟨?_,fun a => ⟨i,a,rfl⟩⟩
  rintro ⟨j,t,e⟩
  exact (trimPoint_inj sel chart e).2 ▸ t

end VertexDecision.Cap.Outline
