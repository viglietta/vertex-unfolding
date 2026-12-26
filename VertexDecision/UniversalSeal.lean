import VertexDecision.UniversalImprintFaces
import VertexDecision.UniversalWriteSocket

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Branches Filter _root_.Topology StrictTree UniversalWrite
open scoped Classical

variable {U K R : Type} {A : Pins U K R} {g : R → V2}

def marks (A : Pins U K R) (g : R → V2) (i : U) := g '' {x | A.owner x = i}

def others (A : Pins U K R) (g : R → V2) (x : R) :=
  g '' {y | A.owner y = A.owner x ∧ y ≠ x}

theorem marks_split (x : R) : A.marks g (A.owner x) = insert (g x) (A.others g x) := by
  ext t
  simp only [marks,others,Set.mem_insert_iff,Set.mem_image,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y,e,rfl⟩
    by_cases d : y = x
    · exact Or.inl (d ▸ rfl)
    exact Or.inr ⟨_,⟨e,d⟩,rfl⟩
  rintro (rfl|⟨y,⟨e,_⟩,rfl⟩)
  · exact ⟨x,rfl,rfl⟩
  exact ⟨_,e,rfl⟩

theorem others_ne (x : R) : (A.others g x).Nonempty :=
  ⟨_,A.along x,⟨A.stays _,A.plates.next_ne _⟩,rfl⟩

theorem ConvexRows.support (c : A.ConvexRows g) (x : R) :
    g x ∉ convexHull ℝ (A.others g x) := by
  let l := A.along.symm x
  let r := A.along x
  let n : V2 := ((g r).2-(g l).2,(g l).1-(g r).1)
  have p : A.along l = x := by simp [l]
  have t : A.owner l = A.owner x := A.prev_stays x
  have q : l ≠ r := fun e => A.long x ((congrArg A.along e).symm.trans p)
  have strict : A.others g x ⊆ {y | dot2 n y < dot2 n (g x)} := by
    rintro _ ⟨y,⟨e,d⟩,rfl⟩
    change dot2 n (g y) < dot2 n (g x)
    have left (ne : y ≠ l) := c l y (t.trans e.symm) ne (by rwa [p])
    rw [p] at left
    by_cases a : y = l
    · subst y
      have b := c x l t.symm d q
      simp only [n,r,Cell.turn,dot2,Plane.det,Prod.fst_sub,Prod.snd_sub] at b ⊢
      linarith only [b]
    have z := left a
    by_cases b : y = r
    · subst y
      simp only [Cell.turn,n,dot2,Plane.det,Prod.fst_sub,Prod.snd_sub] at z ⊢
      linarith only [z]
    have w := c x y e.symm d b
    simp only [n,r,Cell.turn,dot2,Plane.det,Prod.fst_sub,Prod.snd_sub] at z w ⊢
    linarith only [z,w]
  have lin : IsLinearMap ℝ (dot2 n) := by
    constructor <;> intros <;> simp [dot2] <;> ring
  intro mem
  exact lt_irrefl (dot2 n (g x)) (convexHull_min strict (convex_halfSpace_lt lin _) mem)

end VertexDecision.Cap.Pins
