import VertexDecision.Unpinned
import VertexDecision.RootChoice

noncomputable section
namespace VertexDecision.Trace.Build
open Flare Lock Lock.Plate VertexDecision.Array

namespace OrientedPlate

def Similarity (f : V2 → V2) : Prop :=
  ∃ k : ℝ, (∀ x y, sq2 (f x - f y) = k * sq2 (x-y)) ∧
    ∀ x y z, Cell.turn (f x) (f y) (f z) = k * Cell.turn x y z

theorem Similarity.shift {f : V2 → V2} (h : Similarity f) (p : V2) :
    Similarity (fun x => p + f x) := by
  obtain ⟨k,a,b⟩ := h
  exact ⟨k,fun x y => by simpa only [add_sub_add_left_eq_sub] using a x y,
    fun x y z => by simpa only [Cell.turn,add_sub_add_left_eq_sub] using b x y z⟩

theorem similarity_post (p : Post) : Similarity p.placeAt := by
  refine ⟨(2/5)^2,Post.lengths p,?_⟩
  intro x y z
  cases p with
  | mk a w =>
    cases w <;> simp [Post.placeAt,keyMap,world,place,east,Pole.unit,E,N,
      Cell.turn,Plane.det] <;> ring

theorem similarity_footpath (v : V2) : Similarity (footpath v) := by
  refine ⟨sq2 v,?_,?_⟩
  · intro x y
    simp [footpath,place,perp,sq2,dot2]
    ring
  · intro x y z
    simp [footpath,place,perp,sq2,dot2,Cell.turn,Plane.det]
    ring

theorem similarity_hat (v : V2) : Similarity (hat v) := by
  refine ⟨1/25,?_,?_⟩
  · intro x y
    simp [hat,world,place,sq2,dot2]
    ring
  · intro x y z
    simp [hat,world,place,Cell.turn,Plane.det]
    ring

theorem similarity_physical (p : V2) (w : Pole) :
    Similarity (physical p (east w).unit w.unit) := by
  refine ⟨(2/5)^2,physical_dist p (Post.axes w),?_⟩
  intro x y z
  cases w <;> simp [physical,place,east,Pole.unit,E,N,Cell.turn,Plane.det] <;> ring

def reindex (c : Bool) (x : V2) : V2 := if c then (x.1,-x.2) else x

@[simp] theorem reindex_zero (c : Bool) : reindex c 0 = 0 := by
  cases c <;> simp [reindex]

theorem reindex_involutive (c : Bool) (x : V2) :
    reindex c (reindex c x) = x := by
  cases c <;> simp [reindex]

theorem reindex_mem (s : ℝ) (c : Bool) {x : V2} (h : x ∈ tagShape s) :
    reindex c x ∈ tagShape s := by
  cases c
  · exact h
  simp only [tagShape,tagNine,Set.mem_insert_iff,Set.mem_singleton_iff] at h ⊢
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [reindex]

theorem reindex_image (s : ℝ) (c : Bool) :
    reindex c '' tagShape s = tagShape s :=
  Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ h => reindex_mem s c h)
    (fun x h => ⟨_,reindex_mem s c h,reindex_involutive c x⟩)

theorem similarity_tag (s : ℝ) (c : Bool) :
    Similarity (placeTag s c ∘ reindex c) := by
  have h : 0 < 1+s^2 := by positivity
  refine ⟨1/(1+s^2),?_,?_⟩
  · intro x y
    cases c <;> simp [placeTag,reindex,down,flipX,sq2,dot2] <;> field_simp <;> ring
  · intro x y z
    cases c <;> simp [placeTag,reindex,down,flipX,Cell.turn,Plane.det] <;> field_simp <;> ring

theorem Similarity.compose {f g : V2 → V2} (p : Similarity f) (q : Similarity g) :
    Similarity (f ∘ g) := by
  obtain ⟨k,d,t⟩ := p
  obtain ⟨l,e,u⟩ := q
  refine ⟨k*l,?_,?_⟩
  · intro x y
    rw [Function.comp_apply,Function.comp_apply,d,e,mul_assoc]
  · intro x y z
    rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,t,u,mul_assoc]

end OrientedPlate
end VertexDecision.Trace.Build
