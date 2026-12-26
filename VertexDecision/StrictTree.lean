import VertexDecision.StrictContacts

noncomputable section
namespace VertexDecision.StrictTree
open Flare

variable {F V : Type} [Finite V]

structure Tree (F : Type) where
  root : F
  parent : F → F
  rank : F → ℝ
  down : ∀ i, i ≠ root → rank (parent i) < rank i

def Tree.adj (T : Tree F) (i j : F) : Prop :=
  (i ≠ T.root ∧ T.parent i = j) ∨ (j ≠ T.root ∧ T.parent j = i)

variable (pos : V → V3) (uses : F → V → Prop) (d : F → V → V2)

def corners (i : F) : Set V2 := d i '' {v | uses i v}
def rest (i : F) (v : V) : Set V2 := d i '' {w | uses i w ∧ w ≠ v}

def Link (i j : F) (v : V) := uses i v ∧ uses j v ∧ d i v = d j v

def Metric : Prop := ∀ i a b, uses i a → uses i b →
  sq2 (d i a-d i b) = sq3 (pos a-pos b)

def Extreme : Prop := ∀ i v, uses i v →
  (rest uses d i v).Nonempty ∧ d i v ∉ convexHull ℝ (rest uses d i v)

def Exact (T : Tree F) : Prop :=
  ∀ i j, i ≠ j →
    (T.adj i j → ∃ v, Link uses d i j v ∧
      convexHull ℝ (corners uses d i) ∩ convexHull ℝ (corners uses d j) = {d i v}) ∧
    (¬T.adj i j → Disjoint (convexHull ℝ (corners uses d i)) (convexHull ℝ (corners uses d j)))

def Opens : Prop := ∃ (z : F → V → V2) (T : Tree F),
  Metric pos uses z ∧ Extreme uses z ∧ Exact uses z T

def Tests (T : Tree F) : Prop :=
  ∀ i j, i ≠ j →
    (T.adj i j → ∃ v, Link uses d i j v ∧
      PinTest (rest uses d i v) (rest uses d j v) (d i v)) ∧
    (¬T.adj i j → Gap (corners uses d i) (corners uses d j))

def VertexTests : Prop := ∀ i v, uses i v →
  (rest uses d i v).Nonempty ∧ Gap (rest uses d i v) {d i v}

omit [Finite V] in
theorem split_corner {i : F} {v : V} (h : uses i v) :
    corners uses d i = insert (d i v) (rest uses d i v) := by
  ext p
  constructor
  · rintro ⟨w,a,rfl⟩
    by_cases e : w = v
    · exact Or.inl (congrArg (d i) e)
    exact Or.inr ⟨w,⟨a,e⟩,rfl⟩
  rintro (rfl|⟨w,⟨a,_⟩,rfl⟩)
  · exact ⟨v,h,rfl⟩
  exact ⟨w,a,rfl⟩

theorem vertex_iff : Extreme uses d ↔ VertexTests uses d := by
  have fi (i v) : (rest uses d i v).Finite := (Set.toFinite _).image _
  unfold Extreme VertexTests
  simp only [gap_iff (fi _ _) (Set.finite_singleton _),convexHull_singleton,
    Set.disjoint_singleton_right]

theorem exact_iff (T : Tree F) (h : Extreme uses d) : Exact uses d T ↔ Tests uses d T := by
  have fi (i v) : (rest uses d i v).Finite := (Set.toFinite _).image _
  have fc (i) : (corners uses d i).Finite := (Set.toFinite _).image _
  have e (i j : F) (v : V) (a : Link uses d i j v) :
      (convexHull ℝ (corners uses d i) ∩ convexHull ℝ (corners uses d j) = {d i v}) ↔
        PinTest (rest uses d i v) (rest uses d j v) (d i v) := by
    obtain ⟨u,w,t⟩ := a
    rw [split_corner uses d u,split_corner uses d w,← t]
    exact (pin_iff (fi _ _) (fi _ _) (h _ _ u).1 (h _ _ w).1 (h _ _ u).2
      (by rw [t]; exact (h _ _ w).2)).symm
  unfold Exact Tests
  simp only [gap_iff (fc _) (fc _)]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  exact and_congr_left' (forall_congr' (fun _ => exists_congr (fun v => and_congr_right (e i j v))))

theorem opens_iff : Opens pos uses ↔
    ∃ (z : F → V → V2) (T : Tree F), Metric pos uses z ∧ VertexTests uses z ∧ Tests uses z T := by
  constructor
  · rintro ⟨z,T,m,h,r⟩
    exact ⟨z,T,m,(vertex_iff uses z).mp h,(exact_iff uses z T h).mp r⟩
  rintro ⟨z,T,m,h,r⟩
  have e := (vertex_iff uses z).mpr h
  exact ⟨z,T,m,e,(exact_iff uses z T e).mpr r⟩

end VertexDecision.StrictTree
