module

public import ConvexUnfolding.Development.BoundedDevelopmentCertificate

/-!
# Rational area certificates need only polynomial size in the vertex coordinates

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The area need not be present in the encoded instance. When a nonzero rational
area exists, its reduced numerator and denominator have an explicit bound
forced by the rational spatial coordinates themselves.
-/

@[expose] public section

namespace ConvexUnfolding.AreaHeight

open Lean.Grind Std TriangleSemantics RationalTriangleTransfer AffineNormalization
  RationalTreeDevelopment RationalDevelopmentCertificate SpatialDevelopmentCertificate
  ConnectedDevelopment RationalArea EncodedAttachment RationalHeight RootEncoding
  SpatialInputBounds BoundedDevelopmentCertificate

/-- The square of a reduced rational has precisely the squared reduced numerator
and denominator. Hence a `2B` square-height bound gives a `B` root-height bound. -/
theorem height_square_root (d : Rat) (B : Nat) (h : Height (2*B) (d*d)) : Height B d := by
  have he : d*d=d^2 := by simp [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
  unfold Height at h ⊢
  rw [he,Rat.num_pow,Rat.den_pow,Int.natAbs_pow] at h
  have hp : 2^(2*B)=(2^B)^2 := by rw [←Nat.pow_mul]; congr 1; omega
  rw [hp] at h
  exact ⟨(Nat.pow_le_pow_iff_left (by decide : (2 : Nat)≠0)).mp h.1,
    (Nat.pow_le_pow_iff_left (by decide : (2 : Nat)≠0)).mp h.2⟩

/-- Rational doubled area has exponent at most `24B+16`, derived from the actual
coordinate bound and the exact area identity rather than an extra input field. -/
theorem area_height {B : Nat} {s : SpatialTriangle} {delta : Rat}
    (hs : SpatialHeight B s) (ha : AreaCertificate s delta) : Height (24*B+16) delta := by
  obtain ⟨hu,hv⟩ := spatial_sides_height hs
  have hc := cross3_height hu hv
  have hsq := sq3_height hc
  have harea : Height (2*(24*B+16)) (delta*delta) := by
    rw [ha.2]
    exact height_mono hsq (by omega)
  exact height_square_root delta (24*B+16) harea

/-- All spatial coordinate bounds can use the derived uniform coordinate/area exponent. -/
theorem spatial_height_enlarge {B : Nat} {s : SpatialTriangle} (hs : SpatialHeight B s) :
    SpatialHeight (24*B+16) s :=
  ⟨point3_height_mono hs.1 (by omega),point3_height_mono hs.2.1 (by omega),
    point3_height_mono hs.2.2 (by omega)⟩

/-- Explicit output exponent when only the spatial coordinates are counted as input. -/
def coordinateOnlyExponent (F B : Nat) : Nat := certificateExponent F (24*B+16)

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Even if rational doubled areas were not supplied with the input, their
existence produces polynomial-height area witnesses and accepted bounded planar
certificates. The spatial coordinates are the only bounded input quantities. -/
theorem coordinates_only_bounded_certificate (F : Nat) (hF : 0<F) (B : Nat)
    (faces : Nat → SpatialTriangle) (q : Nat → Triangle K)
    (hs : ∀i, i<F → SpatialHeight B (faces i))
    (harea : ∀i, i<F → ∃delta : Rat, AreaCertificate (faces i) delta)
    (hm : ∀i, i<F → Develops (q i) (faces i))
    (hc : Connected F faces q) (hn : PairwiseDisjoint F q) :
    ∃delta : Nat → Rat, ∃out : Nat → RationalTriangle, ∃paths : Nat → List Nat,
      (∀i, i<F → Height (24*B+16) (delta i)) ∧
      checkDevelopment F faces delta (fun i => decodeTriangle (out i)) paths=true ∧
      (∀i, i<F → (out i).Bounded (2^(coordinateOnlyExponent F B))) ∧
      decodeTriangle (out 0)=spatialRoot (faces 0) (delta 0) := by
  classical
  let delta := fun i => if hi : i<F then Classical.choose (harea i hi) else 0
  have ha : ∀i, i<F → AreaCertificate (faces i) (delta i) := by
    intro i hi
    dsimp only [delta]
    rw [dite_eq_left hi]
    exact Classical.choose_spec (harea i hi)
  have hd : ∀i, i<F → Height (24*B+16) (delta i) := fun i hi => area_height (hs i hi) (ha i hi)
  have hs' : ∀i, i<F → SpatialHeight (24*B+16) (faces i) := fun i hi => spatial_height_enlarge (hs i hi)
  obtain ⟨out,paths,hcheck,hbound,hroot,_⟩ := bounded_development_certificate F hF (24*B+16)
    faces delta q hs' hd ha hm hc hn
  exact ⟨delta,out,paths,hd,hcheck,hbound,hroot⟩

end ConvexUnfolding.AreaHeight
