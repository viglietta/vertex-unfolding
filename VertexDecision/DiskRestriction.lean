import VertexDecision.DiskExtract
import VertexDecision.DiskSphere
import VertexDecision.LabelWalls

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare DiskSection
open scoped Classical

variable {V T P B U K R : Type} {r : T}
variable {L : Outline V T P} {special : P} {sel : Nonroot r → Fin 3}
variable {order : Ordinary P sel → Bool}
variable [Fintype P] [Fintype T]
variable {C : Walls.Base L.perm B U} {count : Fintype.card T + 2 = Fintype.card (Option P)}
variable {pos : CoreV V P B sel → V3}
variable {M q δ : ℝ} {rank : UnitDisk P sel → ℝ} {b : Batch (UnitDisk P sel)}

def outlineFloor (pos : CoreV V P B sel → V3) (x : B) := pos (.inr x)

theorem core_plate (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) (C : Walls.Base L.perm B U)
    (count : Fintype.card T + 2 = Fintype.card (Option P))
    (pos : CoreV V P B sel → V3) (u : U) :
    L.coreFace special sel order C count pos (.inl u) =
      FaceOn (outlineFloor pos) C.plate u := by
  funext x
  apply propext
  constructor
  · rintro ⟨y|y,h,rfl⟩
    · exact False.elim h
    · exact ⟨y,h,rfl⟩
  · rintro ⟨y,h,rfl⟩
    exact ⟨.inr y,h,rfl⟩

local notation "Core" => L.coreFace special sel order C count pos
local notation "Actual" => L.shellFace special sel order b.sort C count (install sel pos b)


theorem CoreGeometry.contacts (core : L.CoreGeometry special sel order C count pos)
    (A : Plates U K B R) (eq : C.plate = A.uses) (b : Batch (UnitDisk P sel)) :
    Shell.Contacts (b.faces Core) A.graph (fun k => outlineFloor pos (A.point (A.left k))) := by
  have plate (u : U) : b.faces Core (Shell.plate u) = FaceOn (outlineFloor pos) A.uses u := by
    rw [← eq]
    exact L.core_plate special sel order C count pos u
  constructor
  · exact A.tree
  · intro k
    rw [plate]
    exact ⟨_,⟨A.left k,A.first k,rfl⟩,rfl⟩
  · intro k
    rw [plate]
    exact ⟨_,⟨A.right k,A.second k,(A.joint k).symm⟩,rfl⟩
  · intro x y ne z a c
    rw [plate] at a c
    obtain ⟨_,⟨u,rfl,rfl⟩,rfl⟩ := a
    obtain ⟨_,⟨v,rfl,rfl⟩,e⟩ := c
    have ev : A.point v = A.point u :=
      Sum.inr.inj (core.distinct (a₁ := .inr (A.point v)) (a₂ := .inr (A.point u)) e)
    obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := A.meeting u v ne ev.symm
    · exact ⟨k,rfl,.inl ⟨(A.first k).symm,(A.second k).symm⟩⟩
    · exact ⟨k,congrArg (outlineFloor pos) (A.joint k),.inr ⟨(A.first k).symm,(A.second k).symm⟩⟩

variable [Fintype U]

theorem CoreGeometry.extract (core : L.CoreGeometry special sel order C count pos)
    (h : b.Valid M q Core (rimPos sel pos) rank)
    (G : Links T (Nonroot r)) (conn : G.Connected)
    (A : Plates U K B R) (eq : C.plate = A.uses)
    (root : U) (anchor : L.PrivateAnchor special C root)
    (clear : Shell.Clear M δ Core (rimPos sel pos) (along (second special)))
    (far : ∀ d, 2*M*Shell.range U (SurfaceE P sel) δ ≤ b.t d)
    (dev : Development Actual) (connected : dev.connected) :
    ∃ d : Development (FaceOn (outlineFloor pos) A.uses), d.connected ∧
      ∀ k, d.place (A.graph.left k) (outlineFloor pos (A.point (A.left k))) =
        d.place (A.graph.right k) (outlineFloor pos (A.point (A.left k))) := by
  have r := L.mounts special sel order b.sort C count _ (install_inj core h) G conn root anchor
  rw [install_faces h] at r
  have full : ∃ d : Development (b.faces Core), d.connected := by
    rw [← install_faces h]
    exact ⟨dev,connected⟩
  obtain ⟨d,u⟩ := full
  obtain ⟨a,c⟩ := clear.extract r h core.frame far (core.contacts A eq b) d u
  have index : b.faces Core ∘ Shell.plate = FaceOn (outlineFloor pos) A.uses := by
    rw [← eq]
    exact funext (L.core_plate special sel order C count pos)
  rw [← index]
  exact ⟨Shell.cut d,a,c⟩

end VertexDecision.Cap.Outline
