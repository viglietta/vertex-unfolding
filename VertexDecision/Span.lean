import VertexDecision.PatchTile
import VertexDecision.RingMeet

noncomputable section
namespace VertexDecision.Slice
open Flare Cap.Patch
open scoped Classical

variable {I J : Type} {Y : I → V2} {Z : J → V2} {P Q : Set I} {S R : Set J} {ι : I → J}

def Proper (Y : I → V2) (P : Set I) :=
  ∃ a b c, P = {a,b,c} ∧ Cell.turn (Y a) (Y b) (Y c) ≠ 0

theorem mask (h : Proper Y P) (Q : Set I) : ∃ f : V2 → ℝ, Flat f ∧
    ∀ i ∈ P, f (Y i) = if i ∈ Q then 0 else 1 := by
  obtain ⟨a,b,c,rfl,tri⟩ := h
  let g (i : I) : ℝ := if i ∈ Q then 0 else 1
  let v (i : I) : V3 := ((Y i).1,(Y i).2,0)
  obtain ⟨l,p,u,w,e⟩ := interpolate (v a) (v b) (v c) tri (g a) (g b) (g c)
  refine ⟨lifted l,lifted_flat _,?_⟩
  intro i hi
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
  rcases hi with rfl|rfl|rfl
  · exact u
  · exact w
  · exact e

theorem Proper.injective (h : Proper Y P) : Set.InjOn Y P := by
  intro i a j b e
  obtain ⟨f,_,k⟩ := mask h {i}
  by_contra ne
  have t := k i a
  rw [e,k j b,ite_eq_left (Set.mem_singleton _),ite_eq_right (show j ∉ ({i} : Set I) from Ne.symm ne)] at t
  exact one_ne_zero t

structure Span (Y : I → V2) (P Q : Set I) (ι : I → J) (Z : J → V2) (S : Set J) : Prop where
  full : Z ∘ ι = Y
  legal : Proper Y P
  cover : ∀ j ∈ S, Z j ∈ convexHull ℝ (Y '' P)
  pins : ∀ f : V2 → ℝ, Flat f → (∀ i ∈ P, f (Y i) = if i ∈ Q then 0 else 1) →
    ∀ j ∈ S, 0 ≤ f (Z j) ∧ (f (Z j) = 0 → ∃ i ∈ P ∩ Q, ι i = j)

theorem Span.within (p : Span Y P Q ι Z S) :
    convexHull ℝ (Z '' S) ⊆ convexHull ℝ (Y '' P) :=
  convexHull_min (by rintro _ ⟨j,h,rfl⟩; exact p.cover j h) (convex_convexHull _ _)

def trace (ι : I → J) (S : Set J) (P Q : Set I) := {i | i ∈ P ∩ Q ∧ ι i ∈ S}

theorem Span.trace_on (p : Span Y P Q ι Z S) {x : V2}
    (s : x ∈ convexHull ℝ (Z '' S)) (whereAt : x ∈ convexHull ℝ (Y '' (P ∩ Q))) :
    x ∈ convexHull ℝ (Y '' trace ι S P Q) := by
  obtain ⟨f,l,e⟩ := mask p.legal Q
  have bound : 0 ≤ -f x := by
    apply (high _ (neg l) _ Set.univ _ whereAt).1
    rintro _ ⟨i,⟨a,b⟩,rfl⟩
    exact ⟨by rw [e i a,ite_eq_left b]; simp,fun _ => Set.mem_univ _⟩
  have keep : 0 ≤ f x ∧ (f x = 0 → x ∈ convexHull ℝ (Y '' trace ι S P Q)) := by
    apply high _ l _ _ _ s
    rintro _ ⟨i,hi,rfl⟩
    have h := p.pins f l e i hi
    refine ⟨h.1,?_⟩
    intro eq
    obtain ⟨j,m,rfl⟩ := h.2 eq
    exact ⟨j,⟨m,hi⟩,(congrFun p.full j).symm⟩
  exact keep.2 (le_antisymm (neg_nonneg.mp bound) keep.1)

theorem Span.meet (p : Span Y P Q ι Z S) (q : Span Y Q P ι Z R)
    (h : Meet Y P Q) (few : Few (P ∩ Q)) : Meet Z S R := by
  intro x a b
  have k := h x (p.within a) (q.within b)
  have m := p.trace_on a k
  rw [Set.inter_comm] at k
  have n := q.trace_on b k
  have common := squeezed few (p.legal.injective.mono Set.inter_subset_left)
    (show trace ι S P Q ⊆ P ∩ Q from fun i h => h.1)
    (show trace ι R Q P ⊆ P ∩ Q from fun i h => ⟨h.1.2,h.1.1⟩) m n
  refine convexHull_mono ?_ common
  rintro _ ⟨i,⟨s,t⟩,rfl⟩
  exact ⟨ι i,⟨s.2,t.2⟩,congrFun p.full i⟩

theorem original {i : I} (e : Z ∘ ι = Y) (m : i ∈ P) {f : V2 → ℝ}
    (h : ∀ a ∈ P, f (Y a) = if a ∈ Q then 0 else 1) :
    0 ≤ f (Z (ι i)) ∧ (f (Z (ι i)) = 0 → ∃ k ∈ P ∩ Q, ι k = ι i) := by
  rw [show Z (ι i) = Y i from congrFun e i,h i m]
  split
  · next q => exact ⟨le_rfl,fun _ => ⟨i,⟨m,q⟩,rfl⟩⟩
  · exact ⟨zero_le_one,fun bad => (one_ne_zero bad).elim⟩

theorem center_positive {a b c : I} {p : V2}
    (inside : Cell.Fan p (Y a) (Y b) (Y c)) (ne : ¬({a,b,c} : Set I) ⊆ Q)
    {f : V2 → ℝ} (flat : Flat f)
    (e : ∀ i ∈ ({a,b,c} : Set I), f (Y i) = if i ∈ Q then 0 else 1) :
    0 < f p := by
  have nn (i : I) (h : i ∈ ({a,b,c} : Set I)) : 0 ≤ f (Y i) := by
    rw [e i h]
    split <;> simp
  apply lens flat inside.inside (nn a (by simp)) (nn b (by simp)) (nn c (by simp))
  obtain ⟨i,h,q⟩ := Set.not_subset.mp ne
  have pos : 0 < f (Y i) := by rw [e i h,ite_eq_right q]; exact zero_lt_one
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl <;> tauto

theorem Proper.few (p : Proper Y P) (ne : ¬P ⊆ Q) : Few (P ∩ Q) := by
  obtain ⟨a,b,c,rfl,_⟩ := p
  intro x hx y hy z hz
  simp only [Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy hz
  have notAll : ¬(a ∈ Q ∧ b ∈ Q ∧ c ∈ Q) := by
    rintro ⟨ha,hb,hc⟩
    apply ne
    intro k h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl <;> assumption
  grind

end VertexDecision.Slice
