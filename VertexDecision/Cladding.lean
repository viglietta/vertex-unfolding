import VertexDecision.ProjectedCourt
import VertexDecision.ApexGrid
import VertexDecision.PieceCycles

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare Patch Separation
open scoped Classical

variable {V T P : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool)

structure Cladding (P : Type) (sel : Nonroot r → Fin 3) where
  frame : Ordinary P sel → Frame
  cuts : Ordinary P sel → Cuts
  rates : Ordinary P sel → Rates
  depth : Ordinary P sel → ℝ

variable {sel} (v : Corner V T P → V3) (R : Cladding P sel)

def Cladding.loc (c : Ordinary P sel) := (R.frame c).tip (R.cuts c) (R.rates c) (R.depth c)

def topPos : Vertex V P sel → V3
  | .inl i => v (.inl i)
  | .inr (j,d) => match read d with
    | .inl a => v (.inr (j,a))
    | .inr (k,c) => R.loc c (.inr (k,j))

variable (sel)

def roofFace := FaceOn (topPos v R) (L.holds special sel order)

def sheet (τ : Triangle V T P) := plane (v (.inr τ.a)) (v (.inr τ.b)) (v τ.c)

structure Decked : Prop where
  first : ∀ c, (R.frame c).A = v (.inr (L.arranged special sel order c).a)
  second : ∀ c, (R.frame c).B = v (.inr (L.arranged special sel order c).b)
  last : ∀ c, (R.frame c).C = v (L.arranged special sel order c).c
  inside : ∀ c, (R.frame c).Internal
  short : ∀ c, Frame.Short (R.rates c) (R.depth c)
  good : ∀ c, Certified (R.loc c)
  upright : ∀ c j, (sheet v (L.roof special (chosen sel j))).atPt (R.frame c).D ≠ 0
  skew : ∀ c f, c ≠ f → Skew (R.frame c) (R.frame f) ∨ Skew (R.frame f) (R.frame c)
  sign : ∀ i b, signed (flatPlan v) ((L.roof special i).order b) ≠ 0
  meet : ∀ i j, Slice.Meet (flatPlan v) (marks (L.roof special i)) (marks (L.roof special j))

variable {sel}

theorem on_corner (a : Corner V T P) : topPos v R (corner a) = v a := by cases a <;> rfl

theorem on_mark (m : Row) (c : Ordinary P sel) (j : Fin 3) :
    topPos v R (.inr (j,Patch.tag m c)) = R.loc c (.inr (m,j)) := by
  simp only [topPos,read_tag]

variable (sel)

theorem intact_as_image (j : Join r P) :
    L.roofFace special sel order v R (.inl j) =
    (fun x => ∃ i ∈ marks (L.roof special (chosen sel j)), v i = x) := by
  funext x
  apply propext
  constructor
  · rintro ⟨_,⟨i,h,rfl⟩,rfl⟩
    exact ⟨i,h,(on_corner _ _ _).symm⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨_,⟨i,h,rfl⟩,on_corner _ _ _⟩

theorem marks_use (i : Raw T P) (x : Corner V T P) :
    x ∈ marks (L.roof special i) ↔ L.uses special i x := Iff.rfl

theorem old_edge_side {k : Row} {c : Ordinary P sel} {x : Corner V T P}
    (h : L.holds special sel order (.inr (k,c)) (corner x)) : edgeSide k := by
  obtain ⟨i|⟨m,z⟩,a,e⟩ := h
  · exact ⟨i,a⟩
  exact (corner_ne x m c z e.symm).elim

variable {L special sel order v R}
namespace Decked
variable (g : L.Decked special sel order v R)
include g

theorem on_stamp (c : Ordinary P sel) (x : Socket) :
    topPos v R (L.stamp special sel order c x) = R.loc c x := by
  rcases x with i|⟨m,z⟩
  · change topPos v R (corner _) = _
    rw [on_corner]
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact (g.first c).symm
    · exact (g.second c).symm
    · exact (g.last c).symm
  exact on_mark _ _ _ _ _

theorem cell_face (c : Ordinary P sel) (k : Row) :
    L.roofFace special sel order v R (.inr (k,c)) = cells (R.loc c) k := by
  funext x
  apply propext
  constructor
  · rintro ⟨_,⟨i,h,rfl⟩,rfl⟩
    exact ⟨i,h,(g.on_stamp _ _).symm⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨_,⟨i,h,rfl⟩,g.on_stamp _ _⟩

theorem tile (p : Piece P sel) :
    Tile v (marks (L.roof special (source sel p))) (L.roofFace special sel order v R p) := by
  rcases p with j|⟨k,c⟩
  · rw [intact_as_image]
    exact Tile.basic _ _ _ (g.sign (chosen sel j) false)
  · rw [g.cell_face,source,← marks_order _ (order c)]
    exact Frame.tile (g.first c) (g.second c) (g.last c) (g.sign c.val (order c))
      (g.inside c) (g.short c) (g.good c) k

theorem proper (p q : Piece P sel) (x : V3)
    (a : Hull (L.roofFace special sel order v R p) x)
    (b : Hull (L.roofFace special sel order v R q) x) :
    Hull (fun y => L.roofFace special sel order v R p y ∧ L.roofFace special sel order v R q y) x := by
  by_cases e : source sel p = source sel q
  · rcases q with j|⟨k,c⟩
    · obtain rfl := source_intact sel e
      exact Hull.mono (fun _ u => ⟨u,u⟩) b
    obtain ⟨i,rfl⟩ := source_cell sel (c := c) e
    rw [g.cell_face] at a b
    simp only [g.cell_face]
    exact (g.good c).proper i k x a b
  have no : ¬marks (L.roof special (source sel p)) ⊆ marks (L.roof special (source sel q)) :=
    fun h => e (L.raw_inclusion special fun _ m => h m)
  exact (g.tile p).proper (g.tile q) no (g.meet _ _) a b

end Decked
end VertexDecision.Cap.Outline
