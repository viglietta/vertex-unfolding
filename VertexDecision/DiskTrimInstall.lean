import VertexDecision.DiskTrimIndexed
import VertexDecision.DiskTrimGlobal
import VertexDecision.DiskTrimDegree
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

def trimmed (p : CoreV V P B sel → V3) (b : Batch D) (g : UnitDisk P sel → Fin 3) (W : UnitDisk P sel → V3) :
    TrimV V P B sel → V3
  | .inl v => p v
  | .inr (d,i) => (Trim.profile b g d).pos (b.t d) (W d) (.inr i)

variable {sel}
variable {p : CoreV V P B sel → V3} {b : Batch (UnitDisk P sel)} {g : UnitDisk P sel → Fin 3} {W : UnitDisk P sel → V3}
    {M q : ℝ} {rank : UnitDisk P sel → ℝ}

local notation "WallsAt" => L.coreFace special sel order C count p
local notation "At" => trimmed sel p b g W
local notation "U26" => L.trimUses special sel order b.sort C count g

variable (h : Trim.Global M q (L.coreFace special sel order C count p) (rimPos sel p) rank b g W)
include h

theorem trim_local (d : D) (i : Trim.Pt) :
    At (trimPoint sel b.sort d i) = (Trim.profile b g d).pos (b.t d) (W d) i := by
  rcases i with i|i
  · exact (h.valid.at_base d i).symm
  rfl

theorem trim_faces : FaceOn At U26 = Trim.faces b g W WallsAt := by
  funext f x
  apply propext
  rcases f with f|⟨d,k⟩
  · constructor
    · rintro ⟨i|i,u,rfl⟩
      · exact ⟨i,u,rfl⟩
      contradiction
    · rintro ⟨i,u,rfl⟩
      exact ⟨.inl i,u,rfl⟩
  rw [Trim.faces,Trim.Profile.indexed]
  constructor
  · rintro ⟨_,⟨j,v,rfl⟩,rfl⟩
    exact ⟨j,v,(trim_local h d j).symm⟩
  rintro ⟨j,v,rfl⟩
  exact ⟨trimPoint sel b.sort d j,⟨j,v,rfl⟩,trim_local h d j⟩

theorem trim_planar (core : L.CoreGeometry special sel order C count p) (f : TrimF U P sel) :
    ∃ l : Form, (∀ x, FaceOn At U26 f x → l.atPt x = 0) ∧ ∃ x, l.atPt x ≠ 0 := by
  rw [trim_faces h]
  rcases f with f|⟨d,k⟩
  · exact core.planar f
  exact (h.works d).planar _ _

end VertexDecision.Cap.Outline
