import VertexDecision.UniversalSealClean

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Variants ContactOptions Branches Filter _root_.Topology StrictTree UniversalWrite
open scoped Classical

variable {U K R : Type} {A : Pins U K R} {g : R → V2}

variable {s : U → Stage} {i j : U} {v w : V2}

theorem motion_marks (s : U → Stage) (g : R → V2) (A : Pins U K R) (i : U) (t : ℝ) :
    A.marks (A.motion s g t) i = (s i).pose t '' A.marks g i := by
  rw [marks,marks,Set.image_image]
  apply Set.image_congr
  intro x e
  change A.owner x = i at e
  rw [motion,e]

theorem print_marks (A : Pins U K R) (g : R → V2) (i : U) :
    A.printFace g i = convexHull ℝ (A.marks g i) := rfl

theorem releases.symm (h : A.releases s g i j) : A.releases s g j i :=
  h.mono fun _ q => q.symm

theorem spread_moves [Fintype R] (a : Stage.Speed (s i) v)
    (b : Stage.Speed (s j) w) (f : Spread (A.marks g i) (A.marks g j) v w) :
    A.releases s g i j := by
  let u (i : U) (x : R) := A.owner x = i
  let z (_ : U) := g
  have pair : RetreatPair u z s i j :=
    f.pair a b (fun x h => ⟨x,h,rfl⟩) (fun x h => ⟨x,h,rfl⟩)
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have eq (k : U) : A.printFace (A.motion s g t) k = shape u (adjust s z t) k := by
    rw [print_marks,motion_marks,marks,Set.image_image]
    rfl
  rw [eq,eq]
  exact retreat_gap pair ht

end VertexDecision.Cap.Pins
