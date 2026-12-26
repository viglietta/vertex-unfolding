module

public import ConvexUnfolding.Input.BinaryHullCompleteness

/-!
# Independent extreme-point and face semantics for the actual finite hull

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

Extreme points and faces are defined by ordinary convex-segment properties,
independently of the binary hull validator. No successful-scan field is used
as their meaning.
-/

@[expose] public section
namespace ConvexUnfolding.ExtremeHull

open Lean.Grind Std SupportingFaces FiniteHullGenerators

attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- An extreme point has no nontrivial proper convex decomposition inside the set. -/
def Extreme (C : Point3 K → Prop) (p : Point3 K) : Prop :=
  C p ∧ ∀x y u v, C x → C y → 0<u → 0<v → u+v=1 →
    p=mix u v x y → x=p ∧ y=p

/-- A convex face, defined by the standard segment property. -/
structure IsFace (C F : Point3 K → Prop) : Prop where
  subset : ∀p, F p → C p
  convex : IsConvex F
  segment : ∀x y u v, C x → C y → 0<u → 0<v → u+v=1 →
    F (mix u v x y) → F x ∧ F y

/-- Supporting planes cut out convex faces of the independent convex hull. -/
theorem exposed_isFace (S : Point3 K → Prop) (n : Point3 K) (d : K)
    (hs : ∀p, S p → dot n p≤d) : IsFace (Hull S) (Exposed S n d) := by
  refine ⟨fun _ h => h.1,?_,?_⟩
  · intro p q u v hp hq hu hv huv
    refine ⟨Hull.combine hu hv huv hp.1 hq.1,?_⟩
    rw [dot_mix,hp.2,hq.2]
    grind
  · intro p q u v hp hq hu hv huv he
    have hp' := hull_in_halfspace S n d hs p hp
    have hq' := hull_in_halfspace S n d hs q hq
    have he' : u*dot n p+v*dot n q=d := by rw [←dot_mix]; exact he.2
    have ha := average_at_upper_bound u v _ _ d hu (Preorder.le_of_lt hv) huv hp' hq' he'
    have hb := average_at_upper_bound v u _ _ d hv (Preorder.le_of_lt hu)
      (by grind) hq' hp' (by grind)
    exact ⟨⟨hp,ha⟩,⟨hq,hb⟩⟩

theorem extreme_congr (C D : Point3 K → Prop) (h : ∀p, C p ↔ D p)
    (p : Point3 K) : Extreme C p ↔ Extreme D p := by
  constructor
  · rintro ⟨hp,he⟩
    refine ⟨(h p).mp hp,?_⟩
    intro x y u v hx hy hu hv hs heq
    exact he x y u v ((h x).mpr hx) ((h y).mpr hy) hu hv hs heq
  · rintro ⟨hp,he⟩
    refine ⟨(h p).mpr hp,?_⟩
    intro x y u v hx hy hu hv hs heq
    exact he x y u v ((h x).mp hx) ((h y).mp hy) hu hv hs heq

/-- Extremality in a face implies extremality in the whole convex set. -/
theorem extreme_of_face (C F : Point3 K → Prop) (hf : IsFace C F)
    (p : Point3 K) (hp : Extreme F p) : Extreme C p := by
  refine ⟨hf.subset p hp.1,?_⟩
  intro x y u v hx hy hu hv hs he
  have hm : F (mix u v x y) := he ▸ hp.1
  have hxy := hf.segment x y u v hx hy hu hv hs hm
  exact hp.2 x y u v hxy.1 hxy.2 hu hv hs he

/-- Every extreme point of a finitely generated convex-combination hull was
already a generator. The induction applies to the actual hull witnesses. -/
theorem extreme_hull_generator (S : Point3 K → Prop) (p : Point3 K)
    (hp : Hull S p) : Extreme (Hull S) p → S p := by
  induction hp with
  | point hs => intro _; exact hs
  | @combine p q u v hu hv huv hp hq ihp ihq =>
    intro he
    by_cases hu0 : u=0
    · have hv1 : v=1 := by grind
      have hq' : Extreme (Hull S) q := by simpa [hu0,hv1,mix_zero_left] using he
      simpa [hu0,hv1,mix_zero_left] using ihq hq'
    · by_cases hv0 : v=0
      · have hu1 : u=1 := by grind
        have hp' : Extreme (Hull S) p := by simpa [hv0,hu1,mix_zero_right] using he
        simpa [hv0,hu1,mix_zero_right] using ihp hp'
      · have hup : 0<u := by grind
        have hvp : 0<v := by grind
        have hpe := (he.2 p q u v hp hq hup hvp huv rfl).1
        exact hpe ▸ ihp (hpe.symm ▸ he)

private theorem two_linear_zero (A B C D s t : K)
    (hd : A*D-C*B≠0) (h1 : s*A+t*B=0) (h2 : s*C+t*D=0) : s=0 ∧ t=0 := by
  have hs : s*(A*D-C*B)=0 := by grind
  have ht : t*(A*D-C*B)=0 := by grind
  constructor
  · rcases Field.of_mul_eq_zero hs with h | h
    · exact h
    · exact False.elim (hd h)
  · rcases Field.of_mul_eq_zero ht with h | h
    · exact h
    · exact False.elim (hd h)

/-- Noncollinearity gives uniqueness of the barycentric coordinates of a corner. -/
theorem triangleCombination_at_first (a b c : Point3 K) (α β γ : K)
    (hn : ¬Collinear a b c) (hs : α+β+γ=1)
    (he : triangleCombination a b c α β γ=a) : α=1 ∧ β=0 ∧ γ=0 := by
  have hx := congrArg Point3.x he
  have hy := congrArg Point3.y he
  have hz := congrArg Point3.z he
  simp only [triangleCombination] at hx hy hz
  have hX : β*(b.x-a.x)+γ*(c.x-a.x)=0 := by grind
  have hY : β*(b.y-a.y)+γ*(c.y-a.y)=0 := by grind
  have hZ : β*(b.z-a.z)+γ*(c.z-a.z)=0 := by grind
  have hbg : β=0 ∧ γ=0 := by
    by_cases h1 : (b.y-a.y)*(c.z-a.z)-(b.z-a.z)*(c.y-a.y)=0
    · by_cases h2 : (b.z-a.z)*(c.x-a.x)-(b.x-a.x)*(c.z-a.z)=0
      · have h3 : (b.x-a.x)*(c.y-a.y)-(b.y-a.y)*(c.x-a.x)≠0 := by
          intro h3
          exact hn ⟨h1,h2,h3⟩
        exact two_linear_zero _ _ _ _ _ _ h3 hX hY
      · exact two_linear_zero _ _ _ _ _ _ h2 hZ hX
    · exact two_linear_zero _ _ _ _ _ _ h1 hY hZ
  exact ⟨by grind,hbg⟩

private theorem positive_mix_zero (u v x y : K) (hu : 0<u) (hv : 0<v)
    (hx : 0≤x) (hy : 0≤y) (he : u*x+v*y=0) : x=0 ∧ y=0 := by
  have hux := OrderedRing.mul_nonneg (Preorder.le_of_lt hu) hx
  have hvy := OrderedRing.mul_nonneg (Preorder.le_of_lt hv) hy
  have hux0 : u*x=0 := by grind
  have hvy0 : v*y=0 := by grind
  constructor
  · rcases Field.of_mul_eq_zero hux0 with h | h
    · grind
    · exact h
  · rcases Field.of_mul_eq_zero hvy0 with h | h
    · grind
    · exact h

/-- The first corner of an ordinary noncollinear triangle is an extreme point. -/
theorem triangle_first_extreme (a b c : Point3 K) (hn : ¬Collinear a b c) :
    Extreme (InTriangle a b c) a := by
  refine ⟨(triangle_hull_iff_barycentric a b c a).mp (Hull.point (Or.inl rfl)),?_⟩
  intro x y u v hx hy hu hv huv he
  obtain ⟨α,β,γ,hα,hβ,hγ,hs,hx⟩ := hx
  obtain ⟨α',β',γ',hα',hβ',hγ',hs',hy⟩ := hy
  have hsum : (u*α+v*α')+(u*β+v*β')+(u*γ+v*γ')=1 := by grind
  have hcomb : triangleCombination a b c (u*α+v*α') (u*β+v*β') (u*γ+v*γ')=a := by
    calc
      triangleCombination a b c (u*α+v*α') (u*β+v*β') (u*γ+v*γ') =
          mix u v (triangleCombination a b c α β γ) (triangleCombination a b c α' β' γ') := by
        apply point_ext <;> unfold triangleCombination mix <;> grind
      _ = a := by rw [←hx,←hy]; exact he.symm
  have hweights := triangleCombination_at_first a b c _ _ _ hn hsum hcomb
  have hb0 := positive_mix_zero u v β β' hu hv hβ hβ' hweights.2.1
  have hg0 := positive_mix_zero u v γ γ' hu hv hγ hγ' hweights.2.2
  have ha1 : α=1 := by grind
  have ha1' : α'=1 := by grind
  constructor
  · rw [hx]
    apply point_ext <;> unfold triangleCombination <;> grind
  · rw [hy]
    apply point_ext <;> unfold triangleCombination <;> grind

/-- Cyclic point order does not change the geometric triangle. -/
theorem inTriangle_cycle (a b c p : Point3 K) :
    InTriangle b c a p ↔ InTriangle a b c p := by
  constructor
  · rintro ⟨α,β,γ,hα,hβ,hγ,hs,he⟩
    refine ⟨γ,α,β,hγ,hα,hβ,by grind,?_⟩
    rw [he]
    apply point_ext <;> unfold triangleCombination <;> grind
  · rintro ⟨α,β,γ,hα,hβ,hγ,hs,he⟩
    refine ⟨β,γ,α,hβ,hγ,hα,by grind,?_⟩
    rw [he]
    apply point_ext <;> unfold triangleCombination <;> grind

/-- All three corners are extreme in the independently defined triangle. -/
theorem triangle_corners_extreme (a b c : Point3 K) (hn : ¬Collinear a b c) :
    Extreme (InTriangle a b c) a ∧ Extreme (InTriangle a b c) b ∧
      Extreme (InTriangle a b c) c := by
  refine ⟨triangle_first_extreme a b c hn,?_,?_⟩
  · have hn' : ¬Collinear b c a := fun h => hn ((BinaryTarget.collinear_cycle a b c).mp h)
    exact (extreme_congr _ _ (inTriangle_cycle a b c) b).mp (triangle_first_extreme b c a hn')
  · have hn' : ¬Collinear c a b := fun h =>
      hn ((BinaryTarget.collinear_cycle a b c).mp ((BinaryTarget.collinear_cycle b c a).mp h))
    have he : ∀p, InTriangle c a b p ↔ InTriangle a b c p := fun p =>
      (inTriangle_cycle b c a p).trans (inTriangle_cycle a b c p)
    exact (extreme_congr _ _ he c).mp (triangle_first_extreme c a b hn')

end ConvexUnfolding.ExtremeHull
