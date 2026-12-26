import VertexDecision.SlotSeparation
import VertexDecision.RoofPlan

noncomputable section
namespace VertexDecision.Slice
open Flare Cell

variable {I J : Type} (Y : I → V2) (Z : J → V2) (ι : I → J)
variable (a b u : I) (M : Set V2) (S : Set J)

structure Part : Prop where
  lift : Z ∘ ι = Y
  view : View (Y a) (Y b) (Y u) M
  pieces : ∀ j ∈ S, (∃ i ∈ ({a,b,u} : Set I), ι i = j) ∨
    (Z j ∈ convexHull ℝ (Hood (Y a) (Y b) (Y u) M) ∧
      0 < turn (Y u) (Y a) (Z j) ∧ 0 < turn (Y b) (Y u) (Z j))

def kept (ι : I → J) (P : Set I) (S : Set J) : Set I := {i | i ∈ P ∧ ι i ∈ S}

variable {Y Z ι a b u M S} {x : V2} {P Q : Set I}

theorem Part.cover (p : Part Y Z ι a b u M S)
    (k : x ∈ convexHull ℝ (Z '' S)) :
    x ∈ convexHull ℝ (Y '' ({a,b,u} : Set I)) ∨ Outside (Y a) (Y b) M x := by
  rw [Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton]
  apply p.view.split
  refine convexHull_min ?_ (convex_convexHull _ _) k
  rintro _ ⟨j,e,rfl⟩
  rcases p.pieces _ e with ⟨i,h,rfl⟩|q
  · rw [show Z (ι i) = Y i from congrFun p.lift i]
    apply subset_convexHull
    left
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl <;> simp
  exact q.1

theorem Part.only (p : Part Y Z ι a b u M S) (avoid : ¬(a ∈ Q ∧ b ∈ Q))
    (k : x ∈ convexHull ℝ (Z '' S))
    (support : x ∈ convexHull ℝ (Y '' (({a,b,u} : Set I) ∩ Q))) :
    x ∈ convexHull ℝ (Y '' kept ι {a,b,u} S) := by
  have line : ∃ f : V2 → ℝ, Flat f ∧ (∀ i ∈ ({a,b,u} : Set I), 0 ≤ f (Y i)) ∧
      (∀ i ∈ ({a,b,u} : Set I) ∩ Q, f (Y i) = 0) ∧
      (∀ y, 0 < turn (Y u) (Y a) y → 0 < turn (Y b) (Y u) y → 0 < f y) := by
    by_cases e : b ∈ Q
    · refine ⟨_,through (Y b) (Y u),?_,?_,fun _ _ t => t⟩
      · intro i m
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
        rcases m with rfl|rfl|rfl
        · rw [← rotate]; exact p.view.apex.le
        · exact (start _ _).ge
        · exact (finish _ _).ge
      · rintro i ⟨m,k⟩
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
        rcases m with rfl|rfl|rfl
        · exact (avoid ⟨k,e⟩).elim
        · exact start _ _
        · exact finish _ _
    · refine ⟨_,through (Y u) (Y a),?_,?_,fun _ t _ => t⟩
      · intro i m
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
        rcases m with rfl|rfl|rfl
        · exact (finish _ _).ge
        · rw [rotate];exact p.view.apex.le
        · exact (start _ _).ge
      · rintro i ⟨m,k⟩
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
        rcases m with rfl|rfl|rfl
        · exact finish _ _
        · exact (e k).elim
        · exact start _ _
  obtain ⟨f,fl,old,eq,pos⟩ := line
  have z : 0 ≤ -f x := by
    apply (high _ (neg fl) _ Set.univ _ support).1
    rintro _ ⟨i,m,rfl⟩
    exact ⟨by rw [eq i m];simp,fun _ => Set.mem_univ _⟩
  have v : 0 ≤ f x ∧ (f x = 0 → x ∈ convexHull ℝ (Y '' kept ι {a,b,u} S)) := by
    apply high f fl _ _ _ k
    rintro _ ⟨j,e,rfl⟩
    rcases p.pieces _ e with ⟨i,m,rfl⟩|⟨_,r,l⟩
    · rw [show Z (ι i) = Y i from congrFun p.lift i]
      exact ⟨old _ m,fun _ => ⟨i,⟨m,e⟩,rfl⟩⟩
    · exact ⟨(pos _ r l).le,fun h => ((pos _ r l).ne' h).elim⟩
  exact v.2 (le_antisymm (neg_nonneg.mp z) v.1)

theorem Meet.keep {R : Set J} (h : Meet Y P Q) (p : Proper Y P) (q : Proper Y Q)
    (ne : P ≠ Q) (e : Z ∘ ι = Y)
    (a : x ∈ convexHull ℝ (Y '' kept ι P S))
    (b : x ∈ convexHull ℝ (Y '' kept ι Q R)) :
    x ∈ convexHull ℝ (Z '' (S ∩ R)) := by
  have few : Few (P ∩ Q) := by
    by_cases t : P ⊆ Q
    · rw [Set.inter_comm]
      exact q.few (fun rev => ne (Set.Subset.antisymm t rev))
    exact p.few t
  have m := h.shrink p q few (show kept ι P S ⊆ P from fun _ t => t.1)
    (show kept ι Q R ⊆ Q from fun _ t => t.1) x a b
  refine convexHull_mono ?_ m
  rintro _ ⟨i,⟨l,r⟩,rfl⟩
  exact ⟨ι i,⟨l.2,r.2⟩,congrFun e i⟩

theorem Meet.map (h : Meet Y P Q) (e : Z ∘ ι = Y) : Meet Z (ι '' P) (ι '' Q) := by
  intro x a b
  have eq (W : Set I) : Z '' (ι '' W) = Y '' W := by rw [← e,Set.image_image];rfl
  rw [eq] at a b
  exact convexHull_mono (by
    rintro _ ⟨i,⟨p,q⟩,rfl⟩
    exact ⟨ι i,⟨⟨i,p,rfl⟩,⟨i,q,rfl⟩⟩,congrFun e i⟩) (h x a b)

end VertexDecision.Slice
