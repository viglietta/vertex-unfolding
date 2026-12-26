module

public import ConvexUnfolding.Input.BinaryTargetValidation

/-!
# The complete supporting-triple scan produces genuine exposed triangles

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
The proof derives strict supporting certificates from the actual zero count.
No additional successful-state filter or trusted geometry field is needed.
-/

@[expose] public section

namespace ConvexUnfolding.BinaryTarget

open RationalArea

theorem pointAt_mem (vs : List Q3) (i : Nat) (hi : i<vs.length) : pointAt vs i∈vs := by
  unfold pointAt
  rw [← List.getElem_eq_getD (h:=hi)]
  exact List.getElem_mem hi

theorem three_members {α : Type} (ls : List α) (hl : ls.length=3)
    (a b c p : α) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : a∈ls) (hb : b∈ls) (hc : c∈ls) (hp : p∈ls) : p=a ∨ p=b ∨ p=c := by
  rw [List.eq_getElem_of_length_eq_three ls hl] at ha hb hc hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb hc hp
  grind

theorem supportPoint_injective (p q : Q3) (h : supportPoint p=supportPoint q) : p=q := by
  cases p
  cases q
  simpa [supportPoint] using h

theorem dot3_difference (n p a : Q3) : dot3 n (sub3 p a)=dot3 n p-dot3 n a := by
  unfold dot3 sub3
  grind

theorem strict_support_from_halfspace (vs : List Q3) (a b c n : Q3)
    (ha : a∈vs) (hb : b∈vs) (hc : c∈vs)
    (hpb : dot3 n (sub3 b a)=0) (hpc : dot3 n (sub3 c a)=0)
    (hhalf : ∀p, p∈vs → dot3 n (sub3 p a)≤0)
    (hzero : ∀p, p∈vs → dot3 n (sub3 p a)=0 → p=a ∨ p=b ∨ p=c) :
    SupportingFaces.checkRationalSupport (supportVertices vs)
      (supportPoint a) (supportPoint b) (supportPoint c) (supportPoint n)
      (SupportingFaces.dot (supportPoint n) (supportPoint a))=true := by
  apply (SupportingFaces.checkRationalSupport_correct _ _ _ _ _ _).mpr
  refine ⟨List.mem_map.mpr ⟨a,ha,rfl⟩,List.mem_map.mpr ⟨b,hb,rfl⟩,
    List.mem_map.mpr ⟨c,hc,rfl⟩,rfl,?_,?_,?_⟩
  · change dot3 n b=dot3 n a
    rw [dot3_difference] at hpb
    grind
  · change dot3 n c=dot3 n a
    rw [dot3_difference] at hpc
    grind
  · intro p hp hnot
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have hne : dot3 n (sub3 q a)≠0 := by
      intro hz
      apply hnot
      rcases hzero q hq hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hle := hhalf q hq
    change dot3 n q<dot3 n a
    rw [dot3_difference] at hle hne
    grind

theorem strictSupport_of_zero_count (vs : List Q3) (f : FacetLabel)
    (hf : f∈candidates vs.length) (hs : supporting vs f=true)
    (hz : exactlyThreeZeros vs f=true) : strictSupport vs f=true := by
  have hi := (mem_candidates vs.length f).mp hf
  let a := pointAt vs f.a
  let b := pointAt vs f.b
  let c := pointAt vs f.c
  let n := normal vs f
  have ha : a∈vs := pointAt_mem vs f.a (by omega)
  have hb : b∈vs := pointAt_mem vs f.b (by omega)
  have hc : c∈vs := pointAt_mem vs f.c hi.2.2
  have hnb : dot3 n (sub3 b a)=0 := cross3_dot_left _ _
  have hnc : dot3 n (sub3 c a)=0 := cross3_dot_right _ _
  have hna : dot3 n (sub3 a a)=0 := by unfold sub3 dot3; grind
  simp only [supporting,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hs
  have hn : sq3 (cross3 (sub3 b a) (sub3 c a))≠0 := hs.1
  have hab : a≠b := by
    intro he
    apply hn
    simp [← he,sub3,cross3,sq3,dot3] <;> grind
  have hac : a≠c := by
    intro he
    apply hn
    simp [← he,sub3,cross3,sq3,dot3] <;> grind
  have hbc : b≠c := by
    intro he
    apply hn
    simp [he,sub3,cross3,sq3,dot3] <;> grind
  let zs := vs.filter (fun p => decide (dot3 n (sub3 p a)=0))
  have hzlen : zs.length=3 := by
    simpa [exactlyThreeZeros,signs,List.filter_map,Function.comp_def,zs,a,n] using hz
  have hzonly : ∀p, p∈vs → dot3 n (sub3 p a)=0 → p=a ∨ p=b ∨ p=c := by
    intro p hp hnp
    apply three_members zs hzlen a b c p hab hac hbc
    · exact List.mem_filter.mpr ⟨ha,by simpa using hna⟩
    · exact List.mem_filter.mpr ⟨hb,by simpa using hnb⟩
    · exact List.mem_filter.mpr ⟨hc,by simpa using hnc⟩
    · exact List.mem_filter.mpr ⟨hp,by simpa using hnp⟩
  unfold strictSupport
  rw [Bool.or_eq_true]
  rcases hs.2 with hpos | hneg
  · apply Or.inr
    have hpos' : ∀p, p∈vs → 0≤dot3 n (sub3 p a) := by
      simpa [signs,List.all_eq_true,a,n] using hpos
    have hscale (p : Q3) : dot3 (scale3 (-1) n) (sub3 p a) = -dot3 n (sub3 p a) := by
      unfold scale3 dot3
      grind
    apply strict_support_from_halfspace vs a b c (scale3 (-1) n) ha hb hc
    · rw [hscale,hnb]; grind
    · rw [hscale,hnc]; grind
    · intro p hp
      rw [hscale]
      have := hpos' p hp
      grind
    · intro p hp he
      rw [hscale] at he
      exact hzonly p hp (by grind)
  · apply Or.inl
    apply strict_support_from_halfspace vs a b c n ha hb hc hnb hnc
    · simpa [signs,List.all_eq_true,a,n] using hneg
    · exact hzonly

/-- The finite zero-count hull validator already implies every strict support
test; this guard therefore adds no restriction to the accepted target universe. -/
theorem hullFacets_all_supports (vs : List Q3) (fs : List FacetLabel)
    (h : hullFacets vs=some fs) : checkAllSupports vs fs=true := by
  unfold hullFacets at h
  split at h
  next =>
    dsimp at h
    split at h
    next hc =>
      cases Option.some.inj h
      apply List.all_eq_true.mpr
      intro f hf
      have hf' := List.mem_filter.mp hf
      simp only [Bool.and_eq_true] at hc
      have hall := hc.1
      exact strictSupport_of_zero_count vs f hf'.1 hf'.2 ((List.all_eq_true.mp hall) f hf)
    next => simp at h
  next => simp at h

/-- Every supporting candidate is included, not only a supplied list of faces. -/
theorem hullFacets_membership (vs : List Q3) (fs : List FacetLabel)
    (h : hullFacets vs=some fs) (f : FacetLabel) :
    f∈fs ↔ f∈candidates vs.length ∧ supporting vs f=true := by
  unfold hullFacets at h
  split at h
  next =>
    dsimp at h
    split at h
    next =>
      cases Option.some.inj h
      exact List.mem_filter
    next => simp at h
  next => simp at h

theorem hullFacets_zero_count (vs : List Q3) (fs : List FacetLabel)
    (h : hullFacets vs=some fs) (f : FacetLabel) (hf : f∈fs) :
    exactlyThreeZeros vs f=true := by
  unfold hullFacets at h
  split at h
  next =>
    dsimp at h
    split at h
    next hc =>
      cases Option.some.inj h
      simp only [Bool.and_eq_true] at hc
      exact (List.all_eq_true.mp hc.1) f hf
    next => simp at h
  next => simp at h

variable {K : Type u} [Lean.Grind.Field K]
variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Every enumerated facet is exactly a nondegenerate exposed triangle of the
independently defined convex hull, including nonrational points over `K`.
This does not assert that every real maximal facet has already been captured;
that direction still needs the finite-generator/full-dimension hull theorem. -/
theorem hullFacets_exposed_triangle (vs : List Q3) (fs : List FacetLabel)
    (h : hullFacets vs=some fs) (f : FacetLabel) (hf : f∈fs) :
    ∃ n : Q3, sq3 n≠0 ∧ ∀p : SupportingFaces.Point3 K,
      SupportingFaces.Exposed (SupportingFaces.LiftedVertices (supportVertices vs))
        (SupportingFaces.lift3 (supportPoint n))
        (RationalTriangleTransfer.embed (dot3 n (pointAt vs f.a))) p ↔
      SupportingFaces.InTriangle
        (SupportingFaces.lift3 (supportPoint (pointAt vs f.a)))
        (SupportingFaces.lift3 (supportPoint (pointAt vs f.b)))
        (SupportingFaces.lift3 (supportPoint (pointAt vs f.c))) p := by
  have hmember := (hullFacets_membership vs fs h f).mp hf
  have hstrict := (List.all_eq_true.mp (hullFacets_all_supports vs fs h)) f hf
  have hn : sq3 (normal vs f)≠0 := by
    have hh := hmember.2
    simp only [supporting,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.1
  unfold strictSupport at hstrict
  rw [Bool.or_eq_true] at hstrict
  rcases hstrict with hplus | hminus
  · refine ⟨normal vs f,hn,?_⟩
    intro p
    exact SupportingFaces.checked_face_over_field _ _ _ _ _ _ hplus p
  · refine ⟨scale3 (-1) (normal vs f),?_,?_⟩
    · have he : sq3 (scale3 (-1) (normal vs f))=sq3 (normal vs f) := by
        unfold sq3 dot3 scale3
        grind
      rw [he]
      exact hn
    · intro p
      exact SupportingFaces.checked_face_over_field _ _ _ _ _ _ hminus p

end ConvexUnfolding.BinaryTarget
