import VertexDecision.RingMesh

noncomputable section
namespace VertexDecision.Slice
open Flare Flare.Plane Cell

variable {I : Type} {Y : I → V2} {P : Set I} {a b u v : I} {x : V2}

theorem expand3 {A B C : V2} (tri : 0 < turn A B C) (left : 0 ≤ turn A B x)
    (right : 0 ≤ turn B C x) (base : 0 ≤ turn C A x) :
    x ∈ convexHull ℝ ({A,B,C} : Set V2) := by
  have total : turn A B C = turn A B x + turn B C x + turn C A x := by
    simp [turn,det]; ring
  by_cases e : turn B C x + turn C A x = 0
  · have h : x = C := by
      have eq : (turn A B C) • (x - C) =
          turn B C x • (A - C) + turn C A x • (B - C) := by
        ext <;> simp [turn,det] <;> ring
      rw [show turn B C x = 0 by linarith,show turn C A x = 0 by linarith,
        zero_smul,zero_smul,add_zero] at eq
      exact sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left tri.ne')
    exact subset_convexHull _ _ (by simp [h])
  let s := turn B C x + turn C A x
  have hs : 0 < s := lt_of_le_of_ne (add_nonneg right base) (Ne.symm e)
  let p := (turn B C x/s) • A + (turn C A x/s) • B
  have h : p ∈ convexHull ℝ ({A,B,C} : Set V2) := by
    apply convex_convexHull _ _ (subset_convexHull _ _ (by simp : A ∈ ({A,B,C} : Set V2)))
      (subset_convexHull _ _ (by simp : B ∈ ({A,B,C} : Set V2)))
      (div_nonneg right hs.le) (div_nonneg base hs.le)
    rw [← add_div]; exact div_self hs.ne'
  have eq : x = (s/turn A B C) • p + (turn A B x/turn A B C) • C := by
    have sk := hs.ne'
    have mk := tri.ne'
    ext <;> simp [p] <;> field_simp <;> simp [turn,det] <;> ring
  rw [eq]
  exact convex_convexHull _ _ h (subset_convexHull _ _ (by simp))
    (div_nonneg hs.le tri.le) (div_nonneg left tri.le)
    (by rw [← add_div,div_eq_iff tri.ne']; unfold s; linarith only [total])

theorem test3 {p q : V2} {a b c : I}
    (h : x ∈ convexHull ℝ (Y '' ({a,b,c} : Set I)))
    (fa : 0 ≤ turn p q (Y a)) (fb : 0 ≤ turn p q (Y b))
    (fc : 0 ≤ turn p q (Y c)) : 0 ≤ turn p q x := by
  apply (high _ (through p q) _ Set.univ _ h).1
  rintro _ ⟨i,m,rfl⟩
  refine ⟨?_,fun _ => Set.mem_univ _⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
  rcases m with rfl|rfl|rfl <;> assumption

structure Quad (Y : I → V2) (a b u v : I) : Prop where
  top : 0 < turn (Y a) (Y b) (Y u)
  bottom : 0 < turn (Y b) (Y a) (Y v)
  left : 0 < turn (Y a) (Y v) (Y u)
  right : 0 < turn (Y b) (Y u) (Y v)

namespace Quad
variable (h : Quad Y a b u v)
include h

theorem cover (hx : x ∈ convexHull ℝ (Y '' ({a,u,v} : Set I))) :
    x ∈ convexHull ℝ (Y '' ({a,b,u} : Set I)) ∨
    x ∈ convexHull ℝ (Y '' ({b,a,v} : Set I)) := by
  rcases le_total 0 (turn (Y a) (Y b) x) with pos|neg
  · left
    simp only [Set.image_insert_eq,Set.image_singleton]
    refine expand3 h.top pos (test3 hx ?_ (finish _ _).ge h.right.le)
      (test3 hx (finish _ _).ge (start _ _).ge ?_)
    · rw [rotate,rotate]; exact h.top.le
    · rw [rotate]; exact h.left.le
  · right
    simp only [Set.image_insert_eq,Set.image_singleton]
    refine expand3 h.bottom ?_ (test3 hx (start _ _).ge h.left.le (finish _ _).ge)
      (test3 hx ?_ ?_ (start _ _).ge)
    · rw [rotate,reverse,rotate,rotate,rotate]
      exact neg_nonneg.mpr neg
    · rw [rotate]; exact h.bottom.le
    · rw [rotate]; exact h.right.le

theorem both : Meet Y {a,u,v} {b,v,u} := by
  refine across (a := u) (b := v) ?_ (start _ _).le (finish _ _).le
    (.inl ?_) (.inr ⟨finish _ _,by simp⟩) (.inr ⟨start _ _,by simp⟩)
  · rw [rotate,rotate,reverse]
    exact neg_nonpos.mpr h.left.le
  · rw [rotate,rotate]
    exact h.right

private theorem trim {Q : Set I} (subset : Q ⊆ {a,b,u,v})
    (inc : x ∈ convexHull ℝ (Y '' Q)) (escape : b ∉ Q ∨ a ∉ Q)
    (t : x ∈ convexHull ℝ (Y '' ({a,u,v} : Set I))) :
    x ∈ convexHull ℝ (Y '' (Q ∩ {a,u,v})) := by
  rcases escape with lost|lost
  · exact convexHull_mono (Set.image_mono (by
      intro i m
      refine ⟨m,?_⟩
      have key := subset m
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at key ⊢
      rcases key with rfl|rfl|rfl|rfl <;> tauto)) inc
  have startPos : 0 ≤ turn (Y v) (Y u) x :=
    test3 t (by rw [rotate,rotate]; exact h.left.le) (finish _ _).ge (start _ _).ge
  have bound : 0 ≤ -turn (Y v) (Y u) x ∧ (-turn (Y v) (Y u) x = 0 →
      x ∈ convexHull ℝ (Y '' (Q ∩ {a,u,v}))) := by
    apply high _ (neg (through _ _)) _ _ _ inc
    rintro _ ⟨i,m,rfl⟩
    have k := subset m
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at k
    rcases k with eq|eq|eq|eq <;> subst i
    · exact (lost m).elim
    · have e : 0 < -turn (Y v) (Y u) (Y b) := by
        rw [rotate,rotate,reverse,neg_neg]
        exact h.right
      exact ⟨e.le,fun t => (e.ne' t).elim⟩
    · exact ⟨by rw [finish]; simp,fun _ => ⟨_,⟨m,by simp⟩,rfl⟩⟩
    · exact ⟨by rw [start]; simp,fun _ => ⟨_,⟨m,by simp⟩,rfl⟩⟩
  exact bound.2 (le_antisymm (neg_nonpos.mpr startPos) bound.1)

theorem replace (first : Meet Y {a,b,u} P) (second : Meet Y {b,a,v} P)
    (avoid : ¬ (a ∈ P ∧ b ∈ P)) : Meet Y {a,u,v} P := by
  intro t one two
  have kept (Q : Set I) (c : Q ⊆ {a,b,u,v})
      (k : t ∈ convexHull ℝ (Y '' (Q ∩ P))) :
      t ∈ convexHull ℝ (Y '' (({a,u,v} : Set I) ∩ P)) := by
    have esc : b ∉ Q ∩ P ∨ a ∉ Q ∩ P := by
      by_cases e : b ∈ P
      · exact .inr (fun j => avoid ⟨j.2,e⟩)
      exact .inl (fun j => e j.2)
    exact convexHull_mono (Set.image_mono (show (Q ∩ P) ∩ {a,u,v} ⊆ ({a,u,v} : Set I) ∩ P
      from fun _ z => ⟨z.2,z.1.2⟩)) (h.trim (Set.Subset.trans Set.inter_subset_left c) k esc one)
  rcases h.cover one with i|j
  · exact kept _ (by intro x h'; simp at h' ⊢; tauto) (first _ i two)
  · exact kept _ (by intro x h'; simp at h' ⊢; tauto) (second _ j two)

end Quad
end VertexDecision.Slice
