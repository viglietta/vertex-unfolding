import VertexDecision.UniversalSeal

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Branches Filter _root_.Topology StrictTree UniversalWrite
open scoped Classical

variable {U K R : Type} {A : Pins U K R} {g : R → V2}

variable {x y : R}

theorem seam_iff [Fintype R] (h : A.ConvexRows g) (p : g x = g y) :
    A.printFace g (A.owner x) ∩ A.printFace g (A.owner y) = {g x} ↔
      Disjoint (convexHull ℝ (A.others g x)) (A.printFace g (A.owner y)) ∧
      Disjoint (convexHull ℝ (A.others g y)) (A.printFace g (A.owner x)) := by
  have fin (z : R) : (A.others g z).Finite := (Set.toFinite _).image _
  change convexHull ℝ (A.marks g (A.owner x)) ∩ convexHull ℝ (A.marks g (A.owner y)) = {g x} ↔
    Disjoint (convexHull ℝ (A.others g x)) (convexHull ℝ (A.marks g (A.owner y))) ∧
    Disjoint (convexHull ℝ (A.others g y)) (convexHull ℝ (A.marks g (A.owner x)))
  have b : g x ∉ convexHull ℝ (A.others g y) := by rw [p]; exact h.support y
  rw [marks_split,marks_split,← p,
    ← pin_iff (fin x) (fin y) (others_ne _) (others_ne _) (h.support _) b,PinTest,
    gap_iff (fin x) ((fin y).insert _),gap_iff (fin y) ((fin x).insert _)]

def motion (A : Pins U K R) (s : U → Stage) (g : R → V2) (t : ℝ) (x : R) :=
  (s (A.owner x)).pose t (g x)

variable (s : U → Stage)

theorem motion_zero (A : Pins U K R) (g : R → V2) : A.motion s g 0 = g :=
  funext fun _ => Stage.start _ _

theorem motion_cont (A : Pins U K R) (g : R → V2) (x : R) :
    ContinuousAt (fun t => A.motion s g t x) 0 := Stage.cont _ _

variable [Fintype R]

theorem face_stable {i j : U} (d : Disjoint (A.printFace g i) (A.printFace g j)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Disjoint (A.printFace (A.motion s g t) i) (A.printFace (A.motion s g t) j) :=
  disjoint_motion (g:=A.motion s g) (h:=A.motion s g) (a:=fun x => A.owner x = i)
    (b:=fun x => A.owner x = j) (A.motion_cont s g) (A.motion_cont s g)
    (by rw [A.motion_zero]; exact d)

theorem others_stable {j : U} (d : Disjoint (convexHull ℝ (A.others g x)) (A.printFace g j)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Disjoint (convexHull ℝ (A.others (A.motion s g t) x))
      (A.printFace (A.motion s g t) j) :=
  disjoint_motion (g:=A.motion s g) (h:=A.motion s g) (a:=fun y => A.owner y = A.owner x ∧ y ≠ x)
    (b:=fun y => A.owner y = j) (A.motion_cont s g) (A.motion_cont s g)
    (by rw [A.motion_zero]; exact d)

theorem seam_stable (h : A.ConvexRows g) (p : g x = g y)
    (e : A.printFace g (A.owner x) ∩ A.printFace g (A.owner y) = {g x}) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, A.ConvexRows (A.motion s g t) →
      A.motion s g t x = A.motion s g t y →
      A.printFace (A.motion s g t) (A.owner x) ∩ A.printFace (A.motion s g t) (A.owner y) =
        {A.motion s g t x} := by
  obtain ⟨l,r⟩ := (seam_iff h p).mp e
  filter_upwards [others_stable s l,others_stable s r] with t q d
  exact fun b k => (seam_iff b k).mpr ⟨q,d⟩

end VertexDecision.Cap.Pins
