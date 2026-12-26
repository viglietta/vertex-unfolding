module

public import ConvexUnfolding.Input.BinaryHullSupport
public import ConvexUnfolding.Input.FiniteHullGenerators

/-!
# Sorting noncollinear finite-hull generators into an enumerated facet candidate

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

The source triple consists of actual members of the supplied rational point
list. Sorting uses their actual indices and preserves any predicate on the
points, so supporting-plane membership can be transported without a supplied
facet or an assumed hull-completeness certificate.
-/

@[expose] public section
namespace ConvexUnfolding.BinaryTarget

open RationalArea SupportingFaces FiniteHullGenerators Lean.Grind

variable {K : Type u} [Field K]

/-- Interchanging the first two points preserves affine collinearity. -/
theorem collinear_swap_first (a b c : Point3 K) :
    Collinear b a c ↔ Collinear a b c := by
  unfold Collinear
  constructor <;> rintro ⟨hx,hy,hz⟩ <;> constructor
  all_goals first | exact ⟨by grind,by grind⟩ | grind

/-- Interchanging the last two points preserves affine collinearity. -/
theorem collinear_swap_last (a b c : Point3 K) :
    Collinear a c b ↔ Collinear a b c := by
  unfold Collinear
  constructor <;> rintro ⟨hx,hy,hz⟩ <;> constructor
  all_goals first | exact ⟨by grind,by grind⟩ | grind

/-- Cyclic reindexing preserves affine collinearity. -/
theorem collinear_cycle (a b c : Point3 K) :
    Collinear b c a ↔ Collinear a b c :=
  (collinear_swap_last b a c).trans (collinear_swap_first a b c)

/-- A noncollinear triple has three distinct points. -/
theorem noncollinear_distinct (a b c : Point3 K) (h : ¬Collinear a b c) :
    a≠b ∧ a≠c ∧ b≠c := by
  refine ⟨?_,?_,?_⟩
  · intro he
    subst b
    apply h
    unfold Collinear
    constructor
    · grind
    constructor <;> grind
  · intro he
    subst c
    apply h
    unfold Collinear
    constructor
    · grind
    constructor <;> grind
  · intro he
    subst c
    apply h
    unfold Collinear
    constructor
    · grind
    constructor <;> grind

/-- Every supplied point has an actual finite index, with no default lookup. -/
theorem pointAt_index_of_mem (vs : List Q3) (p : Q3) (hp : p∈vs) :
    ∃i, i<vs.length ∧ pointAt vs i=p := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
  refine ⟨i,hi,?_⟩
  unfold pointAt
  rw [←List.getElem_eq_getD (h:=hi)]
  exact he

/-- Any noncollinear triple of listed points satisfying a pointwise predicate
has a sorted increasing-index representative in the literal candidate scan. -/
theorem sorted_noncollinear_candidate (vs : List Q3) (P : Q3 → Prop)
    (a b c : Q3) (ha : a∈vs) (hb : b∈vs) (hc : c∈vs)
    (hPa : P a) (hPb : P b) (hPc : P c)
    (hn : ¬Collinear (supportPoint a) (supportPoint b) (supportPoint c)) :
    ∃f : FacetLabel, f∈candidates vs.length ∧
      P (pointAt vs f.a) ∧ P (pointAt vs f.b) ∧ P (pointAt vs f.c) ∧
      ¬Collinear (supportPoint (pointAt vs f.a))
        (supportPoint (pointAt vs f.b)) (supportPoint (pointAt vs f.c)) := by
  obtain ⟨i,hi,hia⟩ := pointAt_index_of_mem vs a ha
  obtain ⟨j,hj,hjb⟩ := pointAt_index_of_mem vs b hb
  obtain ⟨k,hk,hkc⟩ := pointAt_index_of_mem vs c hc
  have hd := noncollinear_distinct (supportPoint a) (supportPoint b) (supportPoint c) hn
  have hij : i≠j := by
    intro he
    apply hd.1
    exact congrArg supportPoint (hia.symm.trans ((congrArg (pointAt vs) he).trans hjb))
  have hik : i≠k := by
    intro he
    apply hd.2.1
    exact congrArg supportPoint (hia.symm.trans ((congrArg (pointAt vs) he).trans hkc))
  have hjk : j≠k := by
    intro he
    apply hd.2.2
    exact congrArg supportPoint (hjb.symm.trans ((congrArg (pointAt vs) he).trans hkc))
  have hPi : P (pointAt vs i) := by rw [hia]; exact hPa
  have hPj : P (pointAt vs j) := by rw [hjb]; exact hPb
  have hPk : P (pointAt vs k) := by rw [hkc]; exact hPc
  have hnijk : ¬Collinear (supportPoint (pointAt vs i))
      (supportPoint (pointAt vs j)) (supportPoint (pointAt vs k)) := by
    rw [hia,hjb,hkc]
    exact hn
  have put (x y z : Nat) (hxy : x<y) (hyz : y<z) (hzn : z<vs.length)
      (hx : P (pointAt vs x)) (hy : P (pointAt vs y)) (hz : P (pointAt vs z))
      (hn' : ¬Collinear (supportPoint (pointAt vs x))
        (supportPoint (pointAt vs y)) (supportPoint (pointAt vs z))) :
      ∃f : FacetLabel, f∈candidates vs.length ∧
        P (pointAt vs f.a) ∧ P (pointAt vs f.b) ∧ P (pointAt vs f.c) ∧
        ¬Collinear (supportPoint (pointAt vs f.a))
          (supportPoint (pointAt vs f.b)) (supportPoint (pointAt vs f.c)) :=
    ⟨⟨x,y,z⟩,(mem_candidates vs.length _).mpr ⟨hxy,hyz,hzn⟩,hx,hy,hz,hn'⟩
  by_cases hijlt : i<j
  · by_cases hjklt : j<k
    · exact put i j k hijlt hjklt hk hPi hPj hPk hnijk
    · have hkj : k<j := by omega
      by_cases hiklt : i<k
      · apply put i k j hiklt hkj hj hPi hPk hPj
        intro h
        exact hnijk ((collinear_swap_last _ _ _).mp h)
      · have hki : k<i := by omega
        apply put k i j hki hijlt hj hPk hPi hPj
        intro h
        exact hnijk ((collinear_cycle _ _ _).mp ((collinear_cycle _ _ _).mp h))
  · have hji : j<i := by omega
    by_cases hiklt : i<k
    · apply put j i k hji hiklt hk hPj hPi hPk
      intro h
      exact hnijk ((collinear_swap_first _ _ _).mp h)
    · have hki : k<i := by omega
      by_cases hjklt : j<k
      · apply put j k i hjklt hki hi hPj hPk hPi
        intro h
        exact hnijk ((collinear_cycle _ _ _).mp h)
      · have hkj : k<j := by omega
        apply put k j i hkj hji hi hPk hPj hPi
        intro h
        exact hnijk ((collinear_cycle _ _ _).mp ((collinear_swap_first _ _ _).mp h))

end ConvexUnfolding.BinaryTarget
