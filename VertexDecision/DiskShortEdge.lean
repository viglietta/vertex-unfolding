import VertexDecision.DiskShortDegree
import VertexDecision.DiskShortConvex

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

def shortEdge (x y : ShortV V P B sel) :=
  (∃ a b, L.coreEdge special sel order C count a b ∧ Sum.inl a = x ∧ Sum.inl b = y) ∨
    ∃ d i j, ShortBand.edge (g d) i j ∧ shortPoint sel chart d i = x ∧ shortPoint sel chart d j = y

local notation "E26" => L.shortEdge special sel order chart C count g
local notation "U26" => L.shortUses special sel order chart C count g

theorem short_core (x : CoreV V P B sel) (f : CoreF U P sel) :
    U26 (.inl f) (.inl x) ↔ L.coreUses special sel order C count f x := Iff.rfl

theorem short_at (d : UnitDisk P sel) (p : ShortBand.Panel) (i : ShortBand.Pt) :
    U26 (.inr (d,p)) (shortPoint sel chart d i) ↔ ShortBand.has (g d) p i := by
  refine ⟨?_,fun a => ⟨i,a,rfl⟩⟩
  rintro ⟨j,t,e⟩
  exact (shortPoint_inj sel chart e).2 ▸ t

end VertexDecision.Cap.Outline
