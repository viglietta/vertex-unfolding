import VertexDecision.UniversalOpenShape

noncomputable section
namespace VertexDecision.Ten.Opening
open Flare Branches Connector Filter _root_.Topology

def endPlate (L : ℝ) (j : Bool) : Set V2 :=
  Set.range (localize L (long L) (short L) j)

def raw (m : ℕ) (L : ℝ) (j : Bool) (i : ℕ) : Set V2 :=
  if i = m+3 then endPlate L j else row (World.key L j) m i

variable {L r q : ℝ} {m i : ℕ} {j : Bool}

theorem end_corner (h : Fit L r q) (j : Bool) :
    Entry (Set.range (localize L r q j)) (if j then q else r) ∧
    ∀ x ∈ Set.range (localize L r q j), -1 ≤ x.1 := by
  constructor
  · constructor
    · cases j
      · exact ⟨1,by ext <;> simp [localize,plate]⟩
      exact ⟨3,by ext <;> simp [localize,plate]⟩
    rintro _ ⟨i,rfl⟩
    cases j <;> fin_cases i <;> norm_num [localize,plate,ridge] <;>
      linarith only [h.p,h.p',h.u,h.u',h.lo,h.lo',h.hi,h.hi',h.big]
  rintro _ ⟨i,rfl⟩
  cases j <;> fin_cases i <;> norm_num [localize,plate] <;> linarith only [h.big]

theorem key_bounds (big : 40000 ≤ L) (j : Bool) :
    0 < World.key L j ∧ World.key L j ≤ 1/20000 := by
  have h := (design big).1
  cases j
  · exact ⟨h.p,h.u⟩
  exact ⟨h.p',h.u'⟩

theorem live (h : i ≤ m+2) : raw m L j i = row (World.key L j) m i := by
  exact ite_eq_right (by omega : i ≠ m+3)

theorem raw_entry (big : 40000 ≤ L) (hi : i ≤ m+2) :
    Entry (raw m L j (i+1)) (slope (World.key L j) m i) := by
  by_cases h : i = m+2
  · subst i
    simpa [raw,slope,World.key,endPlate] using (end_corner (design big).1 j).1
  obtain ⟨p,u⟩ := key_bounds big j
  rw [live (by omega)]
  exact row_entry p u (by omega)

theorem raw_left (big : 40000 ≤ L) (m i : ℕ) (j : Bool) :
    ∀ x ∈ raw m L j i, -(11/10) ≤ x.1 := by
  obtain ⟨p,u⟩ := key_bounds big j
  unfold raw
  split
  · intro x hx
    exact le_trans (by norm_num) ((end_corner (design big).1 j).2 _ hx)
  exact fun x hx => ((row_bounds p u m i).span _ hx).1

theorem local_pattern (big : 40000 ≤ L) (m : ℕ) (j : Bool) :
    World.Layout (fun i => convexHull ℝ (raw m L j i)) m L j := by
  refine ⟨big,fun _ _ => convex_convexHull ℝ _,?_,?_,?_,?_⟩
  · intro i h x
    apply subset_convexHull
    rw [live (by omega),show row (World.key L j) m i = basic by
      unfold row; split_ifs <;> first | omega | rfl]
    exact Set.mem_range_self _
  · intro x
    apply subset_convexHull
    rw [live (by omega)]
    simp only [row,Nat.add_right_cancel_iff,show m ≠ m+1 by omega,ite_false,ite_true,pen]
    exact Set.mem_range_self _
  · intro x
    apply subset_convexHull
    simp only [raw,row,Nat.add_right_cancel_iff,show m ≠ m+1 by omega,ite_false,ite_true,tail]
    exact Set.mem_range_self _
  intro x
  apply subset_convexHull
  rw [raw,ite_eq_left rfl]
  exact Set.mem_range_self _

theorem linear_dot (n : V2) : IsLinearMap ℝ (dot2 n) := by
  constructor
  · intro x y; simp [dot2]; ring
  intro x y; simp [dot2]; ring

theorem split_line {A B : Set V2} (n : V2) (r : ℝ)
    (l : ∀ x ∈ A, dot2 n x < r) (h : ∀ x ∈ B, r ≤ dot2 n x) :
    Disjoint (convexHull ℝ A) (convexHull ℝ B) := by
  have a : convexHull ℝ A ⊆ {x | dot2 n x < r} :=
    convexHull_min (fun _ hx => l _ hx) (convex_halfSpace_lt (linear_dot n) _)
  have b : convexHull ℝ B ⊆ {x | r ≤ dot2 n x} :=
    convexHull_min (fun _ hx => h _ hx) (convex_halfSpace_ge (linear_dot n) _)
  exact Set.disjoint_left.mpr fun x i k => (show dot2 n x < r from a i).not_ge (b k)

def sharp (n : V2) : Set V2 := {x | x = 0 ∨ 0 < dot2 n x}

theorem sharp_convex (n : V2) : Convex ℝ (sharp n) := by
  intro x hx y hy a b ha hb hab
  have eq : dot2 n (a • x+b • y) = a * dot2 n x + b * dot2 n y := by simp [dot2]; ring
  rcases ha.eq_or_lt with h|p
  · subst a
    rw [zero_add] at hab
    simpa [hab] using hy
  rcases hb.eq_or_lt with h|q
  · subst b
    rw [add_zero] at hab
    simpa [hab] using hx
  rcases hx with rfl|x' <;> rcases hy with rfl|y'
  · left; simp
  all_goals right; rw [eq]
  · simpa [dot2] using mul_pos q y'
  · simpa [dot2] using mul_pos p x'
  exact add_pos (mul_pos p x') (mul_pos q y')

theorem single {A B : Set V2} (n : V2)
    (a : 0 ∈ A) (b : 0 ∈ B) (hi : A ⊆ sharp n) (lo : ∀ x ∈ B, dot2 n x ≤ 0) :
    convexHull ℝ A ∩ convexHull ℝ B = {0} := by
  have sb : convexHull ℝ B ⊆ {x | dot2 n x ≤ 0} :=
    convexHull_min (fun _ hx => lo _ hx) (convex_halfSpace_le (linear_dot n) _)
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨subset_convexHull ℝ _ a,subset_convexHull ℝ _ b⟩)
  rintro x ⟨l,r⟩
  rcases convexHull_min hi (sharp_convex n) l with h|h
  · exact h
  exact (h.not_ge (sb r)).elim

end VertexDecision.Ten.Opening
