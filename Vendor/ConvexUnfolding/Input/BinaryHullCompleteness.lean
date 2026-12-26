module

public import ConvexUnfolding.Input.BinaryHullSupport
public import ConvexUnfolding.Input.FiniteHullGenerators
public import ConvexUnfolding.Input.BinaryHullSortedTriple

/-!
# Completeness of the actual supporting-triple hull enumeration

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The plane normal may have nonrational coordinates in any ordered field. Its
noncollinear exposed generators force a rational cross-product normal, up to
a nonzero field scalar. The sign transfer makes the actual finite candidate
scan complete for such supporting planes. No list-completeness field is input.
Real/topological maximal-facet terminology remains a separate adapter.
-/

@[expose] public section

namespace ConvexUnfolding.BinaryTarget

open Lean.Grind Std RationalArea SupportingFaces RationalTriangleTransfer FiniteHullGenerators

variable {K : Type u} [Field K]

def fieldZero : Point3 K := ⟨0,0,0⟩
def fieldSub (p q : Point3 K) : Point3 K := ⟨p.x-q.x,p.y-q.y,p.z-q.z⟩
def fieldCross (p q : Point3 K) : Point3 K :=
  ⟨p.y*q.z-p.z*q.y,p.z*q.x-p.x*q.z,p.x*q.y-p.y*q.x⟩
def fieldScale (a : K) (p : Point3 K) : Point3 K := ⟨a*p.x,a*p.y,a*p.z⟩

theorem dot_fieldSub (n p q : Point3 K) : dot n (fieldSub p q)=dot n p-dot n q := by
  unfold dot fieldSub
  grind

theorem dot_fieldScale (a : K) (n p : Point3 K) : dot (fieldScale a n) p=a*dot n p := by
  unfold dot fieldScale
  grind

theorem collinear_iff_fieldCross_zero (a b c : Point3 K) :
    Collinear a b c ↔ fieldCross (fieldSub b a) (fieldSub c a)=fieldZero := by
  constructor
  · rintro ⟨h1,h2,h3⟩
    apply point_ext
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨congrArg Point3.x h,congrArg Point3.y h,congrArg Point3.z h⟩

/-- Every vector orthogonal to two independent edges is a scalar multiple of
 their actual cross product. No ordered-field or finite-hull premise is needed. -/
theorem normal_is_cross_multiple (u v n : Point3 K)
    (hu : dot n u=0) (hv : dot n v=0) (hc : fieldCross u v≠fieldZero) :
    ∃ t : K, n=fieldScale t (fieldCross u v) := by
  have hxy : n.x*(fieldCross u v).y=n.y*(fieldCross u v).x := by
    unfold fieldCross dot at *
    grind
  have hxz : n.x*(fieldCross u v).z=n.z*(fieldCross u v).x := by
    unfold fieldCross dot at *
    grind
  have hyz : n.y*(fieldCross u v).z=n.z*(fieldCross u v).y := by
    unfold fieldCross dot at *
    grind
  by_cases hx : (fieldCross u v).x=0
  · by_cases hy : (fieldCross u v).y=0
    · have hz : (fieldCross u v).z≠0 := by
        intro hz
        apply hc
        apply point_ext <;> assumption
      refine ⟨n.z/(fieldCross u v).z,?_⟩
      apply point_ext <;> unfold fieldScale <;> grind
    · refine ⟨n.y/(fieldCross u v).y,?_⟩
      apply point_ext <;> unfold fieldScale <;> grind
  · refine ⟨n.x/(fieldCross u v).x,?_⟩
    apply point_ext <;> unfold fieldScale <;> grind

/-- A nonzero plane normal has a nonzero proportionality scalar. -/
theorem nonzero_normal_is_cross_multiple (u v n : Point3 K)
    (hu : dot n u=0) (hv : dot n v=0) (hc : fieldCross u v≠fieldZero)
    (hn : n≠fieldZero) :
    ∃ t : K, t≠0 ∧ n=fieldScale t (fieldCross u v) := by
  obtain ⟨t,ht⟩ := normal_is_cross_multiple u v n hu hv hc
  refine ⟨t,?_,ht⟩
  intro hz
  apply hn
  rw [ht,hz]
  apply point_ext <;> unfold fieldScale fieldZero <;> grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

abbrev liftQ (p : Q3) : Point3 K := lift3 (supportPoint p)

theorem fieldSub_liftQ (p q : Q3) :
    fieldSub (liftQ (K:=K) p) (liftQ q)=liftQ (sub3 p q) := by
  apply point_ext <;> simp [fieldSub,liftQ,lift3,supportPoint,sub3,embed_sub]

theorem fieldCross_liftQ (p q : Q3) :
    fieldCross (liftQ (K:=K) p) (liftQ q)=liftQ (cross3 p q) := by
  apply point_ext <;> simp [fieldCross,liftQ,lift3,supportPoint,cross3,embed_sub,embed_mul]

theorem dot_liftQ (p q : Q3) : dot (liftQ (K:=K) p) (liftQ q)=embed (dot3 p q) := by
  exact dot_lift3 (supportPoint p) (supportPoint q)

/-- Rational noncollinearity is exactly the nonzero squared cross-norm test. -/
theorem noncollinear_cross_sq (a b c : Q3)
    (hn : ¬Collinear (supportPoint a) (supportPoint b) (supportPoint c)) :
    sq3 (cross3 (sub3 b a) (sub3 c a))≠0 := by
  let n := cross3 (sub3 b a) (sub3 c a)
  intro hz
  have hx := rational_square_nonneg n.x
  have hy := rational_square_nonneg n.y
  have hz' := rational_square_nonneg n.z
  change n.x*n.x+n.y*n.y+n.z*n.z=0 at hz
  have hx0 : n.x*n.x=0 := by grind
  have hy0 : n.y*n.y=0 := by grind
  have hz0 : n.z*n.z=0 := by grind
  have hx1 : n.x=0 := by rcases Field.of_mul_eq_zero hx0 with h | h <;> exact h
  have hy1 : n.y=0 := by rcases Field.of_mul_eq_zero hy0 with h | h <;> exact h
  have hz1 : n.z=0 := by rcases Field.of_mul_eq_zero hz0 with h | h <;> exact h
  exact hn ⟨hx1,hy1,hz1⟩

/-- A supporting plane through three rational noncollinear points has a
 rational normal up to one nonzero scalar in the ambient ordered field. -/
theorem rational_plane_normal_multiple (a b c : Q3) (n : Point3 K) (d : K)
    (hn : n≠fieldZero)
    (ha : dot n (liftQ a)=d) (hb : dot n (liftQ b)=d) (hc : dot n (liftQ c)=d)
    (habc : ¬Collinear (supportPoint a) (supportPoint b) (supportPoint c)) :
    ∃ t : K, t≠0 ∧ n=fieldScale t (liftQ (cross3 (sub3 b a) (sub3 c a))) := by
  have hu : dot n (fieldSub (liftQ b) (liftQ a))=0 := by
    rw [dot_fieldSub,ha,hb]
    grind
  have hv : dot n (fieldSub (liftQ c) (liftQ a))=0 := by
    rw [dot_fieldSub,ha,hc]
    grind
  have hcross : fieldCross (fieldSub (liftQ (K:=K) b) (liftQ a))
      (fieldSub (liftQ c) (liftQ a))≠fieldZero := by
    intro hz
    have hl := (collinear_iff_fieldCross_zero (liftQ (K:=K) a) (liftQ b) (liftQ c)).mpr hz
    exact habc ((collinear_lift (K:=K) (supportPoint a) (supportPoint b) (supportPoint c)).mp hl)
  obtain ⟨t,ht,he⟩ := nonzero_normal_is_cross_multiple _ _ n hu hv hcross hn
  refine ⟨t,ht,?_⟩
  simpa only [fieldSub_liftQ,fieldCross_liftQ] using he

/-- Scalar relation between the original plane functional and the exact
 rational determinant score used by the executable hull scan. -/
theorem plane_score_relation (a nr v : Q3) (n : Point3 K) (d t : K)
    (hn : n=fieldScale t (liftQ nr)) (ha : dot n (liftQ a)=d) :
    dot n (liftQ v)-d=t*embed (dot3 nr (sub3 v a)) := by
  rw [← ha,hn,dot_fieldScale,dot_fieldScale,dot_liftQ,dot_liftQ,
    dot3_difference,embed_sub]
  grind

/-- A nonzero scalar cannot hide a zero rational score. -/
theorem zero_score_of_plane (a nr v : Q3) (n : Point3 K) (d t : K)
    (ht : t≠0) (hn : n=fieldScale t (liftQ nr))
    (ha : dot n (liftQ a)=d) (hv : dot n (liftQ v)=d) :
    dot3 nr (sub3 v a)=0 := by
  have h := plane_score_relation a nr v n d t hn ha
  have hz : t*embed (K:=K) (dot3 nr (sub3 v a))=0 := by rw [hv] at h; grind
  rcases Field.of_mul_eq_zero hz with h0 | h0
  · exact False.elim (ht h0)
  · exact (embed_eq_zero _).mp h0

/-- The actual supporting-candidate test accepts every noncollinear rational
 triple lying on a nonzero supporting plane, even when its normal is nonrational. -/
theorem supporting_of_field_plane (vs : List Q3) (f : FacetLabel)
    (n : Point3 K) (d : K) (hn : n≠fieldZero)
    (hs : ∀v, v∈vs → dot n (liftQ v)≤d)
    (ha : dot n (liftQ (pointAt vs f.a))=d)
    (hb : dot n (liftQ (pointAt vs f.b))=d)
    (hc : dot n (liftQ (pointAt vs f.c))=d)
    (hnc : ¬Collinear (supportPoint (pointAt vs f.a))
      (supportPoint (pointAt vs f.b)) (supportPoint (pointAt vs f.c))) :
    supporting vs f=true := by
  classical
  obtain ⟨t,ht,he⟩ := rational_plane_normal_multiple
    (pointAt vs f.a) (pointAt vs f.b) (pointAt vs f.c) n d hn ha hb hc hnc
  have hsq : sq3 (normal vs f)≠0 := noncollinear_cross_sq _ _ _ hnc
  have hscore (v : Q3) (hv : v∈vs) :
      t*embed (K:=K) (dot3 (normal vs f) (sub3 v (pointAt vs f.a)))≤0 := by
    have hrel := plane_score_relation (pointAt vs f.a) (normal vs f) v n d t he ha
    have hbound := hs v hv
    grind
  simp only [supporting,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨hsq,?_⟩
  rcases LinearOrder.trichotomy t 0 with hneg | hzero | hpos
  · apply Or.inl
    have hall : ∀v, v∈vs → 0≤dot3 (normal vs f) (sub3 v (pointAt vs f.a)) := by
      intro v hv
      have hbnd := hscore v hv
      by_cases h : 0≤dot3 (normal vs f) (sub3 v (pointAt vs f.a))
      · exact h
      · have hsneg : dot3 (normal vs f) (sub3 v (pointAt vs f.a))<0 := by grind
        have hemb := (embed_negative (K:=K) _).mpr hsneg
        have hprod := OrderedRing.mul_pos (show 0< -t from by grind)
          (show 0< -embed (K:=K) (dot3 (normal vs f) (sub3 v (pointAt vs f.a))) from by grind)
        have hf : False := by grind
        exact hf.elim
    simpa [signs,List.all_eq_true] using hall
  · exact False.elim (ht hzero)
  · apply Or.inr
    have hall : ∀v, v∈vs → dot3 (normal vs f) (sub3 v (pointAt vs f.a))≤0 := by
      intro v hv
      have hbnd := hscore v hv
      by_cases h : dot3 (normal vs f) (sub3 v (pointAt vs f.a))≤0
      · exact h
      · have hspos : 0<dot3 (normal vs f) (sub3 v (pointAt vs f.a)) := by grind
        have hemb := (embed_positive (K:=K) _).mpr hspos
        have hprod := OrderedRing.mul_pos hpos hemb
        have hf : False := by grind
        exact hf.elim
    simpa [signs,List.all_eq_true] using hall

/-- The strict support certificate excludes every other rational vertex from
 the candidate's plane, independently of the sign chosen for its normal. -/
theorem strictSupport_zero_only (vs : List Q3) (f : FacetLabel)
    (hcheck : strictSupport vs f=true) (v : Q3) (hv : v∈vs)
    (hzero : dot3 (normal vs f) (sub3 v (pointAt vs f.a))=0) :
    v=pointAt vs f.a ∨ v=pointAt vs f.b ∨ v=pointAt vs f.c := by
  by_cases hc : v=pointAt vs f.a ∨ v=pointAt vs f.b ∨ v=pointAt vs f.c
  · exact hc
  · have hnot : ¬Corners (supportPoint (pointAt vs f.a))
        (supportPoint (pointAt vs f.b)) (supportPoint (pointAt vs f.c)) (supportPoint v) := by
      intro h
      apply hc
      rcases h with h | h | h
      · exact Or.inl (supportPoint_injective _ _ h)
      · exact Or.inr (Or.inl (supportPoint_injective _ _ h))
      · exact Or.inr (Or.inr (supportPoint_injective _ _ h))
    have hmem : supportPoint v∈supportVertices vs := List.mem_map.mpr ⟨v,hv,rfl⟩
    unfold strictSupport at hcheck
    rw [Bool.or_eq_true] at hcheck
    rcases hcheck with hp | hm
    · have hs := (checkRationalSupport_correct _ _ _ _ _ _).mp hp
      have hlt := hs.strict_other (supportPoint v) hmem hnot
      change dot3 (normal vs f) v<dot3 (normal vs f) (pointAt vs f.a) at hlt
      rw [dot3_difference] at hzero
      have hf : False := by grind
      exact hf.elim
    · have hs := (checkRationalSupport_correct _ _ _ _ _ _).mp hm
      have hlt := hs.strict_other (supportPoint v) hmem hnot
      change dot3 (scale3 (-1) (normal vs f)) v<
        dot3 (scale3 (-1) (normal vs f)) (pointAt vs f.a) at hlt
      simp only [dot3,sub3,scale3] at hlt hzero
      have hf : False := by grind
      exact hf.elim

/-- A returned triangle identifies the exposed face of ANY nonzero supporting
 plane containing its three corners, including a nonrational original plane. -/
theorem returned_triangle_original_plane (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (f : FacetLabel) (hf : f∈fs)
    (n : Point3 K) (d : K) (hn : n≠fieldZero)
    (hs : ∀v, v∈vs → dot n (liftQ v)≤d)
    (ha : dot n (liftQ (pointAt vs f.a))=d)
    (hb : dot n (liftQ (pointAt vs f.b))=d)
    (hc : dot n (liftQ (pointAt vs f.c))=d)
    (hnc : ¬Collinear (supportPoint (pointAt vs f.a))
      (supportPoint (pointAt vs f.b)) (supportPoint (pointAt vs f.c))) :
    ∀p : Point3 K, Exposed (LiftedVertices (supportVertices vs)) n d p ↔
      InTriangle (liftQ (pointAt vs f.a)) (liftQ (pointAt vs f.b))
        (liftQ (pointAt vs f.c)) p := by
  have hmem := (hullFacets_membership vs fs hscan f).mp hf
  have hidx := (mem_candidates vs.length f).mp hmem.1
  have hva : pointAt vs f.a∈vs := pointAt_mem vs f.a (by omega)
  have hvb : pointAt vs f.b∈vs := pointAt_mem vs f.b (by omega)
  have hvc : pointAt vs f.c∈vs := pointAt_mem vs f.c hidx.2.2
  have hcheck := (List.all_eq_true.mp (hullFacets_all_supports vs fs hscan)) f hf
  obtain ⟨t,ht,hprop⟩ := rational_plane_normal_multiple
    (pointAt vs f.a) (pointAt vs f.b) (pointAt vs f.c) n d hn ha hb hc hnc
  have hstrict : StrictTriangleSupport (LiftedVertices (supportVertices vs))
      (liftQ (pointAt vs f.a)) (liftQ (pointAt vs f.b))
      (liftQ (pointAt vs f.c)) n d := by
    refine ⟨?_,?_,?_,ha,hb,hc,?_⟩
    · exact ⟨supportPoint (pointAt vs f.a),List.mem_map.mpr ⟨_,hva,rfl⟩,rfl⟩
    · exact ⟨supportPoint (pointAt vs f.b),List.mem_map.mpr ⟨_,hvb,rfl⟩,rfl⟩
    · exact ⟨supportPoint (pointAt vs f.c),List.mem_map.mpr ⟨_,hvc,rfl⟩,rfl⟩
    · intro p hp hnot
      obtain ⟨v,hv,rfl⟩ := hp
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      have hle := hs w hw
      have hne : dot n (liftQ w)≠d := by
        intro he
        have hzero := zero_score_of_plane (pointAt vs f.a) (normal vs f) w n d t ht hprop ha he
        have hcorner := strictSupport_zero_only vs f hcheck w hw hzero
        apply hnot
        rcases hcorner with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      change dot n (liftQ w)<d
      grind
  intro p
  exact exposed_iff_triangle _ _ _ _ _ _ hstrict p

/-- Algebraic facet completeness of the ACTUAL hull enumeration.
Every nonzero supporting plane with a two-dimensional exposed-face witness
is exactly the geometric triangle of a returned label, even over a nonrational ordered extension.
There is no hypothesis asserting enumeration completeness or prescribing a
successful triple. The generator, sorted indices and normal sign are derived. -/
theorem hullFacets_complete_over_field (vs : List Q3) (fs : List FacetLabel)
    (hscan : hullFacets vs=some fs) (n : Point3 K) (d : K)
    (hn : n≠fieldZero) (hs : ∀v, v∈vs → dot n (liftQ v)≤d)
    (p q r : Point3 K)
    (hp : Exposed (LiftedVertices (supportVertices vs)) n d p)
    (hq : Exposed (LiftedVertices (supportVertices vs)) n d q)
    (hr : Exposed (LiftedVertices (supportVertices vs)) n d r)
    (hnc : ¬Collinear p q r) :
    ∃f : FacetLabel, f∈fs ∧
      ∀x : Point3 K, Exposed (LiftedVertices (supportVertices vs)) n d x ↔
        InTriangle (liftQ (pointAt vs f.a)) (liftQ (pointAt vs f.b))
          (liftQ (pointAt vs f.c)) x := by
  have hs' : ∀v, v∈supportVertices vs → dot n (lift3 v)≤d := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact hs w hw
  obtain ⟨a,b,c,ha,hb,hc,hpa,hpb,hpc,habc⟩ :=
    rational_exposed_generators (supportVertices vs) n d hs' p q r hp hq hr hnc
  obtain ⟨a0,ha0,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b0,hb0,rfl⟩ := List.mem_map.mp hb
  obtain ⟨c0,hc0,rfl⟩ := List.mem_map.mp hc
  obtain ⟨f,hf,hfa,hfb,hfc,hnf⟩ := sorted_noncollinear_candidate vs
    (fun v => dot n (liftQ v)=d) a0 b0 c0 ha0 hb0 hc0 hpa hpb hpc habc
  have hsupp := supporting_of_field_plane vs f n d hn hs hfa hfb hfc hnf
  have hf' : f∈fs := (hullFacets_membership vs fs hscan f).mpr ⟨hf,hsupp⟩
  exact ⟨f,hf',returned_triangle_original_plane vs fs hscan f hf' n d hn hs hfa hfb hfc hnf⟩

end ConvexUnfolding.BinaryTarget
