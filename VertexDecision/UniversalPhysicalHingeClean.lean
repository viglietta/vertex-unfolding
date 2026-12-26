import VertexDecision.UniversalPhysicalHingeLane

noncomputable section
namespace VertexDecision.Universal.PhysicalHinge
open Flare Trace Trace.Build
open VertexDecision.Universal.Lattice (Member rate read unit)
open Ten Ten.Contact Ten.End
open Lock

variable {d δ s h : ℝ} {p b o l r : V2} {u : ℤ}

def touch (a c p : V2) : Member → Member → Set V2
  | .top,.first | .first,.top => {a}
  | .first,.last | .last,.first => {c}
  | .last,.low | .low,.last => {p}
  | _,_ => ∅

theorem clean (a : Range d (s^2)) (x : |p.1| ≤ s^2/100) (t : StrictTether d s h p b)
    (i j : Member) (ne : i ≠ j) :
    convexHull ℝ (draw d s h p b i) ∩ convexHull ℝ (draw d s h p b j) = touch 0 b p i j := by
  have U (k : Member) (n : k ≠ .upperKey) := Set.disjoint_iff_inter_eq_empty.mp (upper_clear a x t k n)
  have V (k : Member) (n : k ≠ .lowerKey) := Set.disjoint_iff_inter_eq_empty.mp (lower_clear a x t k n)
  obtain ⟨e,f,g⟩ := t.orient.2.2.2
  have m := Set.disjoint_iff_inter_eq_empty.mp g
  have n := Set.disjoint_iff_inter_eq_empty.mp t.ends
  have v := Set.disjoint_iff_inter_eq_empty.mp t.crossUp
  cases i <;> cases j <;> try contradiction
  all_goals first
    | exact U _ (by decide)
    | exact V _ (by decide)
    | exact (Set.inter_comm _ _).trans (U _ (by decide))
    | exact (Set.inter_comm _ _).trans (V _ (by decide))
    | exact e
    | exact f
    | exact m
    | exact n
    | exact v
    | exact t.up
    | exact (Set.inter_comm _ _).trans e
    | exact (Set.inter_comm _ _).trans f
    | exact (Set.inter_comm _ _).trans m
    | exact (Set.inter_comm _ _).trans n
    | exact (Set.inter_comm _ _).trans v
    | exact (Set.inter_comm _ _).trans t.up

theorem mapped (f : V2 → V2) (o p b : V2) (i j : Member) :
    f '' touch o b p i j = touch (f o) (f b) (f p) i j := by
  cases i <;> cases j <;> simp only [touch,Set.image_singleton,Set.image_empty]

theorem global_clean (a : Range d (s^2)) (x : |p.1| ≤ s^2/100) (t : StrictTether d s h p b)
    (o : V2) (i j : Member) (ne : i ≠ j) :
    convexHull ℝ ((o+·) '' draw d s h p b i) ∩ convexHull ℝ ((o+·) '' draw d s h p b j) =
      touch o (o+b) (o+p) i j := by
  have f (x y : V2) : sq2 ((o+x)-(o+y)) = sq2 (x-y) := by rw [add_sub_add_left_eq_sub]
  have iso := StrictTree.move_hull (f:=fun z => o+z) f
  rw [iso,iso,← Set.image_inter (StrictTree.move_injective (f:=fun z => o+z) f),clean a x t i j ne,
    mapped,add_zero]

end VertexDecision.Universal.PhysicalHinge
