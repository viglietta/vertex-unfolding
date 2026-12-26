import VertexDecision.FrameOpening
import VertexDecision.CoreFaces

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Patch Slice Separation Filter _root_.Topology
open scoped Classical
variable {V T P B U : Type} {r : T} {sel : Nonroot r → Fin 3}
variable {L : Outline V T P} {special : P} {order : Ordinary P sel → Bool}
variable {v : Corner V T P → V3}

structure Under (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (v : Corner V T P → V3) (y : Vertex V P sel → V3) : Prop where
  corner : ∀ i, y (Patch.corner i) = v i
  mark : ∀ c : Ordinary P sel, ∀ m i, Deep v (marks (L.roof special c.val)) (y (.inr (i,Patch.tag m c)))

variable {y : Vertex V P sel → V3}

def tileSet (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
    (order : Ordinary P sel → Bool) (y : Vertex V P sel → V3) (f : Piece P sel) :=
  {z | FaceOn y (L.holds special sel order) f z}

theorem Under.shell (a : L.Under special sel v y) (order : Ordinary P sel → Bool)
    (f : Piece P sel) (sp : Span v (marks (L.roof special (source sel f)))) :
    Cover v (marks (L.roof special (source sel f))) (L.tileSet special sel order y f) ∧
    Rich v (marks (L.roof special (source sel f))) (L.tileSet special sel order y f) := by
  let Q := marks (L.roof special (source sel f))
  have cl (z) (h : z ∈ L.tileSet special sel order y f) : z ∈ v '' Q ∨ Deep v Q z := by
    obtain ⟨x,k,rfl⟩ := h
    rcases source_cases sel x with ⟨i,rfl⟩|⟨c,m,j,rfl⟩
    · exact .inl ⟨i,L.project special sel order k,(a.corner i).symm⟩
    right
    unfold Q
    rw [L.only_cell special sel order k]
    exact a.mark _ _ _
  constructor
  · refine ⟨sp,fun z h => ?_,fun z h => (cl z h).imp_right And.right⟩
    rcases cl z h with e|e
    · exact sp.cover.within z e
    exact e.1
  rcases f with j|⟨k,c⟩
  · left
    rintro _ ⟨i,h,rfl⟩
    exact ⟨_,⟨i,h,rfl⟩,a.corner i⟩
  right
  have pick : ∃ m i, Sum.inr (m,i) ∈ Patch.cycle k := by
    exact (by decide : ∀ k : Row, ∃ m i, Sum.inr (m,i) ∈ Patch.cycle k) k
  obtain ⟨m,i,h⟩ := pick
  refine ⟨_,?_,(a.mark c m i).2⟩
  exact ⟨_,⟨.inr (m,i),h,rfl⟩,rfl⟩

theorem as_tile [Fintype P] [Fintype T] (L : Outline V T P) (special : P)
    (sel : Nonroot r → Fin 3) (order : Ordinary P sel → Bool)
    (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
    (x : B → V3) (y : Vertex V P sel → V3) (z : Piece P sel) :
    {p | L.coreFace special sel order C count (Sum.elim y x) (topIndex sel z) p} =
      L.tileSet special sel order y z := by
  ext p
  constructor
  · rintro ⟨i|i,h,rfl⟩
    · exact ⟨i,(L.uses_top special sel order C count z i).mp h,rfl⟩
    exact (L.never_ground special sel order C count z i h).elim
  · rintro ⟨i,h,rfl⟩
    exact ⟨.inl i,(L.uses_top special sel order C count z i).mpr h,rfl⟩

theorem as_wall [Fintype P] [Fintype T] (L : Outline V T P) (special : P)
    (sel : Nonroot r → Fin 3) (order : Ordinary P sel → Bool)
    (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))
    (x : B → V3) {y : Vertex V P sel → V3} (j : Option P) (a : L.Under special sel v y) (c : Cladding P sel) :
    L.coreFace special sel order C count (Sum.elim y x) (.inr (wallIndex special sel j)) =
    L.coreFace special sel order C count (Sum.elim (topPos v c) x) (.inr (wallIndex special sel j)) := by
  funext p
  simp only [L.lower_wall,a.corner,on_corner]

end VertexDecision.Cap.Outline
