import VertexDecision.DiskShortIndexed
import VertexDecision.DiskShortGlobal
import VertexDecision.DiskShortDegree
import VertexDecision.DiskSurface

noncomputable section
namespace VertexDecision.Cap.Outline
open DiskSection Flare Flare.Sections
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 450000

variable {V T P B U : Type} {r : T} {L : Outline V T P} {special : P}
    (sel : Nonroot r → Fin 3) {order : Ordinary P sel → Bool}
    [Fintype P] [Fintype T] {C : Walls.Base L.perm B U}
    {count : Fintype.card T + 2 = Fintype.card (Option P)}

local notation "D" => UnitDisk P sel

def shortened (p : CoreV V P B sel → V3) (b : Batch D) (g : UnitDisk P sel → Fin 3) (W : UnitDisk P sel → V3) :
    ShortV V P B sel → V3
  | .inl v => p v
  | .inr (d,i) => (ShortBand.profile b g d).pos (b.t d) (W d) (.inr i)

variable {sel}
variable {p : CoreV V P B sel → V3} {b : Batch (UnitDisk P sel)} {g : UnitDisk P sel → Fin 3} {W : UnitDisk P sel → V3}
    {M q : ℝ} {rank : UnitDisk P sel → ℝ}

local notation "WallsAt" => L.coreFace special sel order C count p
local notation "At" => shortened sel p b g W
local notation "U26" => L.shortUses special sel order b.sort C count g

variable (h : ShortBand.Global M q (L.coreFace special sel order C count p) (rimPos sel p) rank b g W)
include h

theorem short_local (d : D) (i : ShortBand.Pt) :
    At (shortPoint sel b.sort d i) = (ShortBand.profile b g d).pos (b.t d) (W d) i := by
  rcases i with i|i
  · exact (h.valid.at_base d i).symm
  rfl

theorem short_faces : FaceOn At U26 = ShortBand.faces b g W WallsAt := by
  funext f x
  apply propext
  rcases f with f|⟨d,k⟩
  · constructor
    · rintro ⟨i|i,u,rfl⟩
      · exact ⟨i,u,rfl⟩
      contradiction
    · rintro ⟨i,u,rfl⟩
      exact ⟨.inl i,u,rfl⟩
  rw [ShortBand.faces,ShortBand.Profile.indexed]
  constructor
  · rintro ⟨_,⟨j,v,rfl⟩,rfl⟩
    exact ⟨j,v,(short_local h d j).symm⟩
  rintro ⟨j,v,rfl⟩
  exact ⟨shortPoint sel b.sort d j,⟨j,v,rfl⟩,short_local h d j⟩

theorem short_planar (core : L.CoreGeometry special sel order C count p) (f : ShortF U P sel) :
    ∃ l : Form, (∀ x, FaceOn At U26 f x → l.atPt x = 0) ∧ ∃ x, l.atPt x ≠ 0 := by
  rw [short_faces h]
  rcases f with f|⟨d,k⟩
  · exact core.planar f
  exact (h.works d).planar _ _

end VertexDecision.Cap.Outline
