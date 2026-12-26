import VertexDecision.Paper

noncomputable section
namespace VertexDecision.Cap.Pins
open Flare Relation
open scoped Classical

variable {U K R : Type} {A : Pins U K R} {C g : R → V2}
variable [Fintype U] [Fintype R]

def stride (C : R → V2) : ℝ :=
  1 + ∑ x, ∑ y, sq2 (C x-C y)

def radius (_A : Pins U K R) (C : R → V2) :=
  1 + (Fintype.card U : ℝ)*stride C

theorem stride_pos (C : R → V2) : 0 < stride C := by
  apply add_pos_of_pos_of_nonneg zero_lt_one
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Plane.sq_nonneg _

theorem radius_one (A : Pins U K R) (C : R → V2) : 1 ≤ A.radius C :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (stride_pos _).le)

omit [Fintype U] in
theorem Copy.step_bound (h : A.Copy C g) (v : V2 → ℝ)
    (lim : ∀ x y, (v x-v y)^2 ≤ sq2 (x-y))
    (x y : R) (e : A.owner x = A.owner y) : |v (g x)-v (g y)| ≤ Pins.stride C := by
  have u := lim (g x) (g y)
  rw [h.rigid _ _ e] at u
  let f (x y : R) := sq2 (C x-C y)
  have a : f x y ≤ ∑ j, f x j := Finset.single_le_sum (f := f x)
    (fun _ _ => Plane.sq_nonneg _) (Finset.mem_univ y)
  have b : ∑ j, f x j ≤ ∑ i, ∑ j, f i j := Finset.single_le_sum (f := fun i => ∑ j, f i j)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => Plane.sq_nonneg _)) (Finset.mem_univ x)
  have k : (v (g x)-v (g y))^2 ≤ ∑ i, ∑ j, f i j := u.trans (a.trans b)
  rw [abs_le]
  change -(1+∑ i, ∑ j, f i j) ≤ _ ∧ _ ≤ 1+∑ i, ∑ j, f i j
  constructor <;> nlinarith [sq_nonneg (v (g x)-v (g y)-1),sq_nonneg (v (g x)-v (g y)+1)]

theorem Copy.travel (h : A.Copy C g) (v : V2 → ℝ)
    (lim : ∀ x y, (v x-v y)^2 ≤ sq2 (x-y)) (x : R) :
    |v (g x)-v (g A.root)| ≤ A.radius C := by
  have edge {a b : U} (e : A.graph.Adj a b) :
      ∃ i j, A.owner i = a ∧ A.owner j = b ∧ g i = g j := by
    rcases e with ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨_,_,A.first i,A.second i,h.pin i⟩
    · exact ⟨_,_,A.second i,A.first i,(h.pin i).symm⟩
  have reach (a : U) (path : ReflTransGen A.graph.Adj (A.owner A.root) a) :
      ∃ s : Finset U, a ∈ s ∧ ∀ y, A.owner y ∈ s →
        |v (g y)-v (g A.root)| ≤ (s.card : ℝ)*stride C := by
    induction path with
    | refl =>
      refine ⟨{_},Finset.mem_singleton_self _,?_⟩
      intro y e
      simpa using h.step_bound v lim y A.root (Finset.mem_singleton.mp e)
    | @tail b c _ e ih =>
      obtain ⟨s,m,k⟩ := ih
      by_cases old : c ∈ s
      · exact ⟨s,old,k⟩
      obtain ⟨i,j,u,w,z⟩ := edge e
      refine ⟨insert c s,Finset.mem_insert_self _ _,?_⟩
      intro y t
      rw [Finset.card_insert_of_notMem old,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      rcases Finset.mem_insert.mp t with new|f
      · have r := k i (u.symm ▸ m)
        rw [z] at r
        exact (abs_sub_le _ (v (g j)) _).trans (by
          rw [add_comm ((s.card : ℝ)*stride C)]
          exact add_le_add (h.step_bound v lim y j (new.trans w.symm)) r)
      exact (k y f).trans (le_add_of_nonneg_right (stride_pos _).le)
  obtain ⟨s,u,t⟩ := reach _ (A.tree.1 _ (A.owner x))
  exact (t x u).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ s))
    (stride_pos _).le).trans (le_add_of_nonneg_left zero_le_one))

end VertexDecision.Cap.Pins
