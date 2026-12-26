module

public import ConvexUnfolding.Development.PlaneRigidity

/-!
# Explicit equal-Gram normalization of planar triangles

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The constructed affine map takes one nondegenerate root triangle to another
with the same Gram matrix, preserves squared distances, and preserves and
reflects positive-barycentric interior intersection.
-/

@[expose] public section

namespace ConvexUnfolding.AffineNormalization

open Lean.Grind Std TriangleSemantics PlaneRigidity

attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The two ordered bases have the same Euclidean Gram matrix. -/
def SameGram (u v u' v' : Point K) : Prop :=
  sq u'=sq u ∧ dot u' v'=dot u v ∧ sq v'=sq v

/-- A linear map expressed in a hinge and its quarter-turn, with an optional reflection. -/
def frameMap (u u' : Point K) (ε : K) (x : Point K) : Point K :=
  hinge u' (dot u x / sq u) (ε * det u x / sq u)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- The map is linear with respect to subtraction. -/
theorem frameMap_sub (u u' x y : Point K) (ε : K) :
    frameMap u u' ε (sub x y) = sub (frameMap u u' ε x) (frameMap u u' ε y) := by
  apply Prod.ext <;> unfold frameMap hinge dot det sub <;> grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- The zero vector is fixed by the linear part. -/
theorem frameMap_zero (u u' : Point K) (ε : K) : frameMap u u' ε zero = zero := by
  apply Prod.ext <;> unfold frameMap hinge dot det zero <;> grind

/-- The first hinge is mapped to its prescribed target. -/
theorem frameMap_first (u u' : Point K) (ε : K) (hu : sq u≠0) :
    frameMap u u' ε u = u' := by
  apply Prod.ext <;> unfold frameMap hinge sq dot det at * <;> grind

/-- Equal hinge lengths and a sign of squared value one make the map orthogonal. -/
theorem frameMap_dot (u u' x y : Point K) (ε : K) (hu : sq u≠0)
    (hlen : sq u'=sq u) (hε : ε*ε=1) :
    dot (frameMap u u' ε x) (frameMap u u' ε y) = dot x y := by
  have hp := lagrange_polarized u x y
  unfold frameMap
  rw [hinge_dot]
  grind

/-- Nonzero determinant implies a nonzero hinge norm. -/
theorem nonzero_hinge_of_det (u v : Point K) (hd : det u v≠0) : sq u≠0 := by
  intro hz
  have hu := (sq_zero_iff u).mp hz
  have he : det u v=0 := by rw [hu]; unfold det zero; grind
  exact hd he

/-- Equal Gram matrices give equal determinant squares. -/
theorem sameGram_determinants (u v u' v' : Point K) (hg : SameGram u v u' v') :
    det u' v'*det u' v'=det u v*det u v := by
  obtain ⟨hs, hp, ht⟩ := hg
  have h1 := lagrange u v
  have h2 := lagrange u' v'
  grind

/-- The determinant ratio is exactly a sign, without choosing a square root. -/
theorem determinant_ratio_square (u v u' v' : Point K)
    (hd : det u v≠0) (hg : SameGram u v u' v') :
    (det u' v'/det u v)*(det u' v'/det u v)=1 := by
  have hh := sameGram_determinants u v u' v' hg
  grind

/-- The chosen determinant ratio also maps the second root side correctly. -/
theorem frameMap_second (u v u' v' : Point K)
    (hd : det u v≠0) (hg : SameGram u v u' v') :
    frameMap u u' (det u' v'/det u v) v = v' := by
  obtain ⟨hs, hp, ht⟩ := hg
  have hu := nonzero_hinge_of_det u v hd
  have hu' : sq u'≠0 := by grind
  have hv' := hinge_reconstruction u' v' hu'
  calc
    frameMap u u' (det u' v'/det u v) v =
        hinge u' (dot u' v'/sq u') (det u' v'/sq u') := by
      unfold frameMap
      congr 1 <;> grind
    _ = v' := hv'.symm

/-- Equality of all three squared side lengths implies equality of the Gram matrix. -/
theorem sameGram_of_three_sides (u v u' v' : Point K)
    (hu : sq u'=sq u) (hv : sq v'=sq v)
    (huv : sq (sub u' v')=sq (sub u v)) : SameGram u v u' v' := by
  refine ⟨hu, ?_, hv⟩
  rw [sq_sub, sq_sub] at huv
  grind

/-- Apply a point map to the three ordered triangle corners. -/
def mapTriangle (f : Point K → Point K) (t : Triangle K) : Triangle K :=
  ⟨f t.a, f t.b, f t.c⟩

/-- The Gram matrix of the two triangles' sides from their first corners agrees. -/
def RootGram (s t : Triangle K) : Prop :=
  SameGram (sub s.b s.a) (sub s.c s.a) (sub t.b t.a) (sub t.c t.a)

/-- The explicit affine map taking the source root frame to the target root frame. -/
def normalize (s t : Triangle K) (x : Point K) : Point K :=
  add t.a (frameMap (sub s.b s.a) (sub t.b t.a)
    (det (sub t.b t.a) (sub t.c t.a) / det (sub s.b s.a) (sub s.c s.a)) (sub x s.a))

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- Nondegeneracy is equivalently expressed by the side-vector determinant. -/
theorem orient_as_det (s : Triangle K) : orient s.a s.b s.c = det (sub s.b s.a) (sub s.c s.a) := rfl

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- Normalization preserves vector differences through its linear part. -/
theorem normalize_difference (s t : Triangle K) (x y : Point K) :
    sub (normalize s t x) (normalize s t y) =
      frameMap (sub s.b s.a) (sub t.b t.a)
        (det (sub t.b t.a) (sub t.c t.a) / det (sub s.b s.a) (sub s.c s.a)) (sub x y) := by
  apply Prod.ext <;> unfold normalize add frameMap hinge sub dot det <;> grind

/-- The explicit affine normalization is an isometry of squared Euclidean distances. -/
theorem normalize_squared_distance (s t : Triangle K)
    (hd : orient s.a s.b s.c≠0) (hg : RootGram s t) (x y : Point K) :
    sq (sub (normalize s t x) (normalize s t y)) = sq (sub x y) := by
  rw [normalize_difference]
  have hu := nonzero_hinge_of_det (sub s.b s.a) (sub s.c s.a) hd
  have he := determinant_ratio_square (sub s.b s.a) (sub s.c s.a)
    (sub t.b t.a) (sub t.c t.a) hd hg
  exact frameMap_dot _ _ _ _ _ hu hg.1 he

/-- Zero vector difference is equality of the two points. -/
theorem sub_zero_iff (x y : Point K) : sub x y=zero ↔ x=y := by
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;> unfold sub zero at * <;> grind
  · intro h
    subst y
    apply Prod.ext <;> unfold sub zero <;> grind

/-- Normalization is injective. -/
theorem normalize_injective (s t : Triangle K)
    (hd : orient s.a s.b s.c≠0) (hg : RootGram s t)
    (x y : Point K) (h : normalize s t x=normalize s t y) : x=y := by
  have hm := normalize_squared_distance s t hd hg x y
  have hz : sub (normalize s t x) (normalize s t y)=zero := (sub_zero_iff _ _).mpr h
  have hs : sq (sub x y)=0 := by
    rw [hz, (sq_zero_iff (zero : Point K)).mpr rfl] at hm
    exact hm.symm
  exact (sub_zero_iff x y).mp ((sq_zero_iff _).mp hs)

/-- The first root corner goes to the first target corner. -/
theorem normalize_first (s t : Triangle K) : normalize s t s.a=t.a := by
  unfold normalize
  rw [(sub_zero_iff s.a s.a).mpr rfl, frameMap_zero]
  apply Prod.ext <;> unfold add zero <;> grind

/-- The second root corner goes to the second target corner. -/
theorem normalize_second (s t : Triangle K) (hd : orient s.a s.b s.c≠0) :
    normalize s t s.b=t.b := by
  unfold normalize
  rw [frameMap_first _ _ _ (nonzero_hinge_of_det (sub s.b s.a) (sub s.c s.a) hd)]
  apply Prod.ext <;> unfold add sub <;> grind

/-- The third root corner goes to the third target corner. -/
theorem normalize_third (s t : Triangle K) (hd : orient s.a s.b s.c≠0) (hg : RootGram s t) :
    normalize s t s.c=t.c := by
  unfold normalize
  rw [frameMap_second (sub s.b s.a) (sub s.c s.a) (sub t.b t.a) (sub t.c t.a) hd hg]
  apply Prod.ext <;> unfold add sub <;> grind

/-- The entire source root triangle is mapped exactly to the prescribed target. -/
theorem normalize_root (s t : Triangle K) (hd : orient s.a s.b s.c≠0) (hg : RootGram s t) :
    mapTriangle (normalize s t) s=t := by
  have h1 := normalize_first s t
  have h2 := normalize_second s t hd
  have h3 := normalize_third s t hd hg
  cases t
  simp_all [mapTriangle]

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- A combination of three points, written by its corners. -/
private theorem comb3 (x y z : Point K) (α β γ : K) :
    combination ⟨x, y, z⟩ α β γ = (α*x.1 + β*y.1 + γ*z.1, α*x.2 + β*y.2 + γ*z.2) := rfl

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- The linear part of `frameMap` commutes with combinations. -/
private theorem frameMap_comb (u u' : Point K) (ε : K) (x y z : Point K) (α β γ : K) :
    frameMap u u' ε (combination ⟨x, y, z⟩ α β γ) =
      combination ⟨frameMap u u' ε x, frameMap u u' ε y, frameMap u u' ε z⟩ α β γ := by
  have hd : dot u (combination ⟨x, y, z⟩ α β γ) = α*dot u x + β*dot u y + γ*dot u z := by
    rw [comb3]; unfold dot; grind
  have he : det u (combination ⟨x, y, z⟩ α β γ) = α*det u x + β*det u y + γ*det u z := by
    rw [comb3]; unfold det; grind
  unfold frameMap
  rw [hd, he]
  generalize dot u x = a1
  generalize dot u y = a2
  generalize dot u z = a3
  generalize det u x = b1
  generalize det u y = b2
  generalize det u z = b3
  generalize sq u = q
  rw [comb3]
  apply Prod.ext <;> unfold hinge <;> grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem sub_comb (q : Triangle K) (p : Point K) (α β γ : K) (h : α+β+γ=1) :
    sub (combination q α β γ) p = combination ⟨sub q.a p, sub q.b p, sub q.c p⟩ α β γ := by
  rw [comb3]; unfold combination sub
  apply Prod.ext <;> grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem add_comb (p x y z : Point K) (α β γ : K) (h : α+β+γ=1) :
    add p (combination ⟨x, y, z⟩ α β γ) = combination ⟨add p x, add p y, add p z⟩ α β γ := by
  rw [comb3, comb3]; unfold add
  apply Prod.ext <;> grind

/-- Normalization commutes with every affine combination of three corners. -/
theorem normalize_combination (s t q : Triangle K) (α β γ : K) (h : α+β+γ=1) :
    normalize s t (combination q α β γ) =
      combination (mapTriangle (normalize s t) q) α β γ := by
  unfold normalize
  rw [sub_comb q s.a α β γ h, frameMap_comb, add_comb _ _ _ _ α β γ h]
  rfl

/-- Affine-combination preservation is the precise property used for interior transport. -/
def PreservesCombinations (f : Point K → Point K) : Prop :=
  ∀ q : Triangle K, ∀ α β γ : K, α+β+γ=1 →
    f (combination q α β γ)=combination (mapTriangle f q) α β γ

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- An affine image interior consists exactly of images of positive barycentric points. -/
theorem interior_map (f : Point K → Point K) (hf : PreservesCombinations f)
    (t : Triangle K) (z : Point K) :
    Interior (mapTriangle f t) z ↔ ∃ p : Point K, Interior t p ∧ f p=z := by
  constructor
  · intro ⟨α, β, γ, hα, hβ, hγ, hs, hz⟩
    refine ⟨combination t α β γ, ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩, ?_⟩
    exact (hf t α β γ hs).trans hz.symm
  · intro ⟨p, ⟨α, β, γ, hα, hβ, hγ, hs, hp⟩, hz⟩
    refine ⟨α, β, γ, hα, hβ, hγ, hs, ?_⟩
    rw [← hz, hp, hf t α β γ hs]

/-- Injective affine maps preserve and reflect semantic interior disjointness. -/
theorem disjoint_map (f : Point K → Point K) (hf : PreservesCombinations f)
    (hinj : ∀ x y : Point K, f x=f y → x=y) (s t : Triangle K) :
    InteriorsDisjoint (mapTriangle f s) (mapTriangle f t) ↔ InteriorsDisjoint s t := by
  constructor
  · intro h p ⟨hsp, htp⟩
    exact h (f p) ⟨(interior_map f hf s _).mpr ⟨p, hsp, rfl⟩,
      (interior_map f hf t _).mpr ⟨p, htp, rfl⟩⟩
  · intro h z ⟨hsz, htz⟩
    obtain ⟨p, hp, hpz⟩ := (interior_map f hf s z).mp hsz
    obtain ⟨q, hq, hqz⟩ := (interior_map f hf t z).mp htz
    have he := hinj p q (hpz.trans hqz.symm)
    subst q
    exact h p ⟨hp, hq⟩

/-- Equal-Gram root normalization preserves and reflects interior disjointness
for every pair of triangles elsewhere in the development. -/
theorem normalize_disjoint (s t a b : Triangle K)
    (hd : orient s.a s.b s.c≠0) (hg : RootGram s t) :
    InteriorsDisjoint (mapTriangle (normalize s t) a) (mapTriangle (normalize s t) b) ↔
      InteriorsDisjoint a b :=
  disjoint_map (normalize s t) (normalize_combination s t)
    (normalize_injective s t hd hg) a b

end ConvexUnfolding.AffineNormalization
