import VertexDecision.WallOuter

noncomputable section
namespace VertexDecision.Slice
open Flare
open scoped Classical

variable {V : Type} {Y : V → V2} {P Q S R : Set V}

theorem Span.sub (p : Proper Y P) (h : S ⊆ P) : Span Y P Q id Y S := by
  refine ⟨rfl,p,?_,?_⟩
  · exact fun i m => subset_convexHull _ _ ⟨i,h m,rfl⟩
  · exact fun f _ k i m => original rfl (h m) k

theorem Meet.shrink (a : Meet Y P Q) (p : Proper Y P) (q : Proper Y Q)
    (few : Few (P ∩ Q)) (s : S ⊆ P) (r : R ⊆ Q) : Meet Y S R :=
  (Span.sub p s).meet (Span.sub q r) a few

theorem Meet.separate (a : Meet Y S R) (dis : ∀ i ∈ S, i ∉ R)
    (s : S.Finite) (r : R.Finite) (ps : S.Nonempty) (pr : R.Nonempty) :
    ∃ n : V2, ∃ c : ℝ, (∀ i ∈ S, c < dot2 n (Y i)) ∧ (∀ i ∈ R, dot2 n (Y i) < c) := by
  let diff : Set V2 := (fun e : V × V => Y e.1 - Y e.2) '' (S ×ˢ R)
  let A := convexHull ℝ (Y '' S)
  let B := convexHull ℝ (Y '' R)
  let D : Set V2 := {d | ∃ x ∈ A, ∃ y ∈ B, x-y=d}
  have cv : Convex ℝ D := by
    rintro _ ⟨x,hx,y,hy,rfl⟩ _ ⟨u,hu,v,hv,rfl⟩ b c hb hc bc
    refine ⟨_,convex_convexHull _ _ hx hu hb hc bc,_,convex_convexHull _ _ hy hv hb hc bc,?_⟩
    ext <;> simp <;> ring
  have sub : diff ⊆ D := by
    rintro _ ⟨⟨i,j⟩,⟨m,n⟩,rfl⟩
    exact ⟨Y i,subset_convexHull _ _ ⟨i,m,rfl⟩,Y j,subset_convexHull _ _ ⟨j,n,rfl⟩,rfl⟩
  have avoid : (0:V2) ∉ convexHull ℝ diff := by
    intro e
    obtain ⟨x,hx,y,hy,k⟩ := convexHull_min sub cv e
    have same := sub_eq_zero.mp k
    subst y
    have bad := a x hx hy
    have empty : S ∩ R = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i h => dis i h.1 h.2
    simp [empty] at bad
  obtain ⟨n,test⟩ := Separation.positive_functional diff ((s.prod r).image _) avoid
  obtain ⟨i,m,u⟩ := Finset.exists_min_image s.toFinset (fun i => dot2 n (Y i))
    (by obtain ⟨i,k⟩ := ps;exact ⟨i,(s.mem_toFinset).mpr k⟩)
  obtain ⟨j,k,v⟩ := Finset.exists_max_image r.toFinset (fun j => dot2 n (Y j))
    (by obtain ⟨i,k⟩ := pr;exact ⟨i,(r.mem_toFinset).mpr k⟩)
  simp only [Set.Finite.mem_toFinset] at m k u v
  have pos := test _ ⟨(i,j),⟨m,k⟩,rfl⟩
  have lt : dot2 n (Y j) < dot2 n (Y i) := by
    simp [dot2] at pos ⊢
    linarith
  exact ⟨n,(dot2 n (Y j)+dot2 n (Y i))/2,fun x h => by linarith [u x h],
    fun x h => by linarith [v x h]⟩

theorem low_strict {n : V2} {c : ℝ} (pos : ∀ i ∈ P, dot2 n (Y i) < c)
    {x : V2} (hx : x ∈ convexHull ℝ (Y '' P)) : dot2 n x < c := by
  have cv : Convex ℝ {y : V2 | dot2 n y < c} := by
    intro u hu v hv a b ha hb e
    change dot2 n u < c at hu
    change dot2 n v < c at hv
    change dot2 n (a • u + b • v) < c
    have z := linear n c u v a b e
    have m := mul_nonpos_of_nonneg_of_nonpos ha (sub_neg.mpr hu).le
    have k := mul_nonpos_of_nonneg_of_nonpos hb (sub_neg.mpr hv).le
    rcases ha.eq_or_lt with t|t
    · have l : 0 < b := by linarith
      linarith [mul_neg_of_pos_of_neg l (sub_neg.mpr hv)]
    linarith [mul_neg_of_pos_of_neg t (sub_neg.mpr hu)]
  exact convexHull_min (by rintro _ ⟨i,h,rfl⟩; exact pos i h) cv hx

end VertexDecision.Slice

namespace VertexDecision.Cap.Outline
open Flare Slice

variable {V T P : Type} (L : Outline V T P)

def pairAt (s : Side T) : Set V := {L.base s,L.base (turn s)}

theorem pair_subset (s : Side T) : L.pairAt s ⊆ L.block s := by
  intro a h
  simp [pairAt,block] at *
  tauto

variable {L} {low : V → V2} {s j : Side T}

theorem pair_distinct (dis : ∀ i ∈ L.pairAt s, i ∉ L.pairAt j) : s.2 ≠ j.2 := by
  intro e
  rcases sideTrio e with rfl|rfl|rfl
  · exact dis (L.base j) (by simp [pairAt]) (by simp [pairAt])
  · exact dis (L.base (turn s)) (by simp [pairAt]) (by simp [pairAt])
  · exact dis (L.base s) (by simp [pairAt]) (by simp [pairAt])

theorem pair_apart (o : L.Oriented low) (simple : L.Simple) (mesh : L.LowMesh low)
    (dis : ∀ i ∈ L.pairAt s, i ∉ L.pairAt j) :
    ∃ n : V2, ∃ c : ℝ, (∀ i ∈ L.pairAt s, c < dot2 n (low i)) ∧
      (∀ i ∈ L.pairAt j, dot2 n (low i) < c) := by
  have proper (k) : Proper low (L.block k) := ⟨_,_,_,rfl,(o k).ne'⟩
  have few := (proper s).few (simple.missing o (pair_distinct dis))
  have meet := (mesh s j).shrink (proper s) (proper j) few (L.pair_subset s) (L.pair_subset j)
  exact meet.separate dis (by simp [pairAt]) (by simp [pairAt]) (by simp [pairAt]) (by simp [pairAt])

theorem pair_block (o : L.Oriented low) (simple : L.Simple) (mesh : L.LowMesh low)
    (dis : ∀ i ∈ L.pairAt s, i ∉ L.block j) :
    ∃ n : V2, ∃ c : ℝ, (∀ i ∈ L.pairAt s, c < dot2 n (low i)) ∧
      (∀ i ∈ L.block j, dot2 n (low i) < c) := by
  have proper (k) : Proper low (L.block k) := ⟨_,_,_,rfl,(o k).ne'⟩
  have diff : ∀ i ∈ L.pairAt s, i ∉ L.pairAt j := fun i h e => dis i h (L.pair_subset _ e)
  have few := (proper s).few (simple.missing o (pair_distinct diff))
  have meet := (mesh s j).shrink (proper s) (proper j) few (L.pair_subset s) (Set.Subset.refl _)
  exact meet.separate dis (by simp [pairAt]) (by simp [block]) (by simp [pairAt]) (by simp [block])

end VertexDecision.Cap.Outline
