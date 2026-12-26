import VertexDecision.UniversalMeasureOpen

noncomputable section
namespace VertexDecision.Universal.Measure
open Flare Ten.End UniversalWrite
open Lock.Plate (hand)
open PhysicalHinge (Direct turn turn_view turn_direct shift shift_view shift_direct)
open Ten.World (Pose)
open Branches (Turn)
open Supply.Bank (input)
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option Elab.async false

variable {d δ t : ℝ} {u : ℤ} {x y o v w : V2} {up b : Bool}

variable {q : Pull}

structure Station (d δ : ℝ) (v : V2) (q : Pull) : Prop where
  lower : Disjoint (jaw d δ v q false true) (jaw d δ v q false false)
  upper : Disjoint (jaw d δ v q true true) (jaw d δ v q true false)
  cross : ∀ i j, Disjoint (jaw d δ v q false i) (jaw d δ v q true j)
  pin : convexHull ℝ (stick v) ∩ jaw d δ v q false true = {0}
  tip : convexHull ℝ (stick v) ∩ cap d δ v = {v}
  right : Disjoint (convexHull ℝ (stick v)) (jaw d δ v q false false)
  bar : ∀ b, Disjoint (convexHull ℝ (stick v)) (jaw d δ v q true b)
  head : ∀ b, Disjoint (cap d δ v) (jaw d δ v q true b)
  away : ∀ b, Disjoint (jaw d δ v q false b) (cap d δ v)

theorem base (a : Range d δ) (g : Span v) (p : Opens q) :
    convexHull ℝ (stick v) ∩ jaw d δ v q false true = {0} := by
  rw [base_jaw _ _ _ p]
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨subset_convexHull ℝ _ (Beam.point v).1,subset_convexHull ℝ _ (Jaw.pins d δ false true).2.1⟩)
  rintro x ⟨w,k⟩
  have l := (beam_hull g w).1
  have r := (lower_hull a k).2.1
  simp [abs_le,hand] at l r
  apply Set.mem_singleton_iff.mpr
  apply Prod.ext <;> simp <;> linarith only [l,r]

theorem tip (a : Range d δ) (g : Span v) :
    convexHull ℝ (stick v) ∩ cap d δ v = {v} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨subset_convexHull ℝ _ (Beam.point v).2.1,
      subset_convexHull ℝ _ ⟨0,pendant_zero d δ,add_zero v⟩⟩)
  rintro x ⟨w,k⟩
  have l := abs_le.mp (beam_hull g w).2
  have r := (cap_at a k).2.1
  apply Set.mem_singleton_iff.mpr
  apply Prod.ext <;> linarith only [l,r]

theorem clear (a : Range d δ) (g : Span v) (p : Opens q) : Station d δ v q := by
  refine ⟨?_,?_,?_,base a g p,tip a g,?_,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro x l r
    have v := (lower a l).1
    have w := (lower a r).1
    simp [hand,p.base] at v w
    linarith only [v,w,p.loose]
  · apply Set.disjoint_left.mpr
    intro x l r
    have v := (upper a p l).1
    have w := (upper a p r).1
    simp [hand] at v w
    linarith only [v,w]
  · intro i j
    exact Set.disjoint_left.mpr fun x l r =>
      by linarith only [(lower a l).2.2,(upper a p r).2.2.2,g.lo]
  · apply Set.disjoint_left.mpr
    intro x l r
    have y := abs_le.mp (beam_hull g l).1
    have z := (lower a r).2.1
    simp [hand] at z
    linarith only [y,z,p.loose]
  · intro b
    apply Set.disjoint_left.mpr
    intro x l r
    have y := abs_le.mp (beam_hull g l).2
    have z := (upper a p r).2.1
    cases b <;> simp [hand] at z <;> linarith only [y,z]
  · intro b
    apply Set.disjoint_left.mpr
    intro x l r
    have y := abs_le.mp (cap_at a l).1
    have z := (upper a p r).2.2.1
    cases b <;> simp [hand] at z <;> linarith only [y,z]
  intro b
  exact Set.disjoint_left.mpr fun x l r =>
    by linarith only [(lower a l).2.2,(cap_at a r).2.1,g.lo]

end VertexDecision.Universal.Measure
