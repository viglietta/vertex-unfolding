import VertexDecision.WallStart

noncomputable section
namespace VertexDecision.Cap.Pins.Parameters
open Flare Outline Patch DiskSection

def Facing {U K R : Type} [Fintype R] (A : Pins U K R) {j : A.Tile}
    (sel : Nonroot j → Fin 3) (order : Ordinary A.WallIndex sel → Bool)
    (v : Apex A) (C : Cladding A.WallIndex sel) (η : ℝ) :=
  (∀ k : Join j A.WallIndex, let τ := A.plan.roof A.plates.special (chosen sel k)
    CopyAt η (A.plan.roofFace A.plates.special sel order v C (.inl k))
      (v (.inr τ.a)) (v (.inr τ.b))) ∧
  ∀ c m, ∃ w : Bool → Bool, CopyAt η (cells (C.loc c) m)
    (C.loc c (port m false (w false))) (C.loc c (port m true (w true)))

end VertexDecision.Cap.Pins.Parameters
