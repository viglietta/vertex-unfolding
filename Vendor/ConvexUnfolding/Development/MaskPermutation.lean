module

public import ConvexUnfolding.Development.DeterministicTreeChecker

/-!
# The six actual corner permutations used by the labeled-mask adapter

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

Every permutation below acts on both the spatial face and its developed
triangle.  The metric and positive-barycentric predicates are the existing
independent geometric predicates, not new acceptance definitions.
-/

@[expose] public section

namespace ConvexUnfolding.MaskPermutation

open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity
  AffineNormalization RationalTreeDevelopment RationalDevelopmentCertificate
  SpatialDevelopmentCertificate ConnectedDevelopment CanonicalTreeUnfolding

inductive Order where
  | abc | acb | bac | bca | cab | cba
  deriving DecidableEq, Repr

def Order.inverse : Order → Order
  | .abc => .abc | .acb => .acb | .bac => .bac
  | .bca => .cab | .cab => .bca | .cba => .cba

def Order.first : Order → Fin 3
  | .abc | .acb => 0 | .bac | .bca => 1 | .cab | .cba => 2

def Order.second : Order → Fin 3
  | .abc | .cba => 1 | .acb | .bca => 2 | .bac | .cab => 0

def Order.third : Order → Fin 3
  | .abc | .bac => 2 | .acb | .cab => 1 | .bca | .cba => 0

def Order.index (p : Order) (i : Fin 3) : Fin 3 :=
  if i.val=0 then p.first else if i.val=1 then p.second else p.third

def fromPair (a b : Fin 3) : Order :=
  if a=0 then (if b=1 then .abc else .acb)
  else if a=1 then (if b=0 then .bac else .bca)
  else (if b=0 then .cab else .cba)

def permute {K : Type u} (p : Order) (q : Triangle K) : Triangle K :=
  ⟨corner q p.first, corner q p.second, corner q p.third⟩

def spatial (p : Order) (q : SpatialTriangle) : SpatialTriangle :=
  ⟨spatialCorner q p.first, spatialCorner q p.second, spatialCorner q p.third⟩

theorem fin3_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega

@[simp] theorem inverse_inverse (p : Order) : p.inverse.inverse=p := by cases p <;> rfl

@[simp] theorem index_inverse (p : Order) (i : Fin 3) :
    p.inverse.index (p.index i)=i := by
  cases p <;> rcases fin3_cases i with rfl | rfl | rfl <;> rfl

@[simp] theorem inverse_index (p : Order) (i : Fin 3) :
    p.index (p.inverse.index i)=i := by
  simpa only [inverse_inverse] using index_inverse p.inverse i

theorem fromPair_first (a b : Fin 3) (h : a≠b) : (fromPair a b).first=a := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;> simp_all [fromPair,Order.first]

theorem fromPair_second (a b : Fin 3) (h : a≠b) : (fromPair a b).second=b := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;> simp_all [fromPair,Order.second]

@[simp] theorem corner_permute {K : Type u} (p : Order) (q : Triangle K) (i : Fin 3) :
    corner (permute p q) i=corner q (p.index i) := by
  rcases fin3_cases i with rfl | rfl | rfl <;> rfl

@[simp] theorem spatialCorner_spatial (p : Order) (q : SpatialTriangle) (i : Fin 3) :
    spatialCorner (spatial p q) i=spatialCorner q (p.index i) := by
  rcases fin3_cases i with rfl | rfl | rfl <;> rfl

@[simp] theorem permute_inverse {K : Type u} (p : Order) (q : Triangle K) :
    permute p.inverse (permute p q)=q := by cases p <;> cases q <;> rfl

@[simp] theorem spatial_inverse (p : Order) (q : SpatialTriangle) :
    spatial p.inverse (spatial p q)=q := by cases p <;> cases q <;> rfl

@[simp] theorem permute_abc {K : Type u} (q : Triangle K) : permute .abc q=q := by
  cases q; rfl

@[simp] theorem spatial_abc (q : SpatialTriangle) : spatial .abc q=q := by cases q; rfl

private theorem spatial_third_difference (s : SpatialTriangle) :
    RationalArea.sub3 (sideU s) (sideV s)=RationalArea.sub3 s.b s.c := by
  cases s
  simp only [sideU,sideV,RationalArea.sub3]
  congr 1 <;> grind

private theorem spatial_distance_self (p : RationalArea.Q3) :
    RationalArea.sq3 (RationalArea.sub3 p p)=0 := by
  unfold RationalArea.sq3 RationalArea.sub3 RationalArea.dot3
  grind

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

private theorem distance_self (p : Point K) : sq (sub p p)=0 := by
  unfold sq sub dot
  grind

/-- The existing three physical equations entail every pair of corner equations. -/
theorem develops_corners (q : Triangle K) (s : SpatialTriangle)
    (h : Develops q s) (i j : Fin 3) :
    sq (sub (corner q i) (corner q j)) =
      embed (RationalArea.sq3
        (RationalArea.sub3 (spatialCorner s i) (spatialCorner s j))) := by
  obtain ⟨hab,hac,hbc⟩ := h
  rw [spatial_third_difference] at hbc
  change sq (sub q.b q.a)=embed (RationalArea.sq3 (RationalArea.sub3 s.b s.a)) at hab
  change sq (sub q.c q.a)=embed (RationalArea.sq3 (RationalArea.sub3 s.c s.a)) at hac
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [corner,spatialCorner] <;> dsimp
  · rw [distance_self,spatial_distance_self,embed_zero]
  · rw [squared_distance_symm,hab,spatial_squared_distance_symm]
  · rw [squared_distance_symm,hac,spatial_squared_distance_symm]
  · exact hab
  · rw [distance_self,spatial_distance_self,embed_zero]
  · exact hbc
  · exact hac
  · rw [squared_distance_symm,hbc,spatial_squared_distance_symm]
  · rw [distance_self,spatial_distance_self,embed_zero]

/-- Simultaneous corner permutation preserves the original metric semantics. -/
theorem develops_permute (p : Order) (q : Triangle K) (s : SpatialTriangle)
    (h : Develops q s) : Develops (permute p q) (spatial p s) := by
  refine ⟨develops_corners q s h p.second p.first,
    develops_corners q s h p.third p.first,?_⟩
  rw [spatial_third_difference]
  exact develops_corners q s h p.second p.third

@[simp] theorem develops_permute_iff (p : Order) (q : Triangle K) (s : SpatialTriangle) :
    Develops (permute p q) (spatial p s) ↔ Develops q s := by
  constructor
  · intro h
    simpa only [permute_inverse,spatial_inverse] using develops_permute p.inverse _ _ h
  · exact develops_permute p q s

/-- Squared spatial area is unchanged by all six permutations. -/
theorem area_permute (p : Order) (s : SpatialTriangle) (d : Rat)
    (h : AreaCertificate s d) : AreaCertificate (spatial p s) d := by
  refine ⟨h.1,?_⟩
  have hneg (v : RationalArea.Q3) :
      RationalArea.sq3 (RationalArea.scale3 (-1) v)=RationalArea.sq3 v := by
    unfold RationalArea.sq3 RationalArea.dot3 RationalArea.scale3
    grind
  have he : RationalArea.cross3 (sideU (spatial p s)) (sideV (spatial p s)) =
      match p with
      | .abc | .bca | .cab => RationalArea.cross3 (sideU s) (sideV s)
      | .acb | .bac | .cba => RationalArea.scale3 (-1)
          (RationalArea.cross3 (sideU s) (sideV s)) := by
    cases p <;> cases s <;>
      simp only [spatial,Order.first,Order.second,Order.third,spatialCorner,sideU,sideV,
        RationalArea.sub3,RationalArea.cross3,RationalArea.scale3]
    all_goals congr 1 <;> grind
  rw [he]
  cases p <;> simp only [hneg] <;> exact h.2

@[simp] theorem area_permute_iff (p : Order) (s : SpatialTriangle) (d : Rat) :
    AreaCertificate (spatial p s) d ↔ AreaCertificate s d := by
  constructor
  · intro h
    simpa only [spatial_inverse] using area_permute p.inverse _ _ h
  · exact area_permute p s d


/-- Positive-barycentric interiors do not depend on corner order. -/
@[simp] theorem interior_permute (p : Order) (q : Triangle K) (z : Point K) :
    Interior (permute p q) z ↔ Interior q z := by
  have hp : p.first≠p.second := by cases p <;> decide
  have h := hingeView_interior q p.first p.second hp z
  have he : remaining p.first p.second=p.third := by cases p <;> decide
  simpa only [permute,hingeView,he] using h

@[simp] theorem disjoint_permute (p r : Order) (q t : Triangle K) :
    InteriorsDisjoint (permute p q) (permute r t) ↔ InteriorsDisjoint q t := by
  simp only [InteriorsDisjoint,interior_permute]

end ConvexUnfolding.MaskPermutation
