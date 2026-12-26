module

public import ConvexUnfolding.Development.AffineNormalization

/-!
# Rational completeness for rooted triangle developments

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

An existing development over an actual ordered field is normalized at a rational
root. Exact rational metric data and a rational doubled area then force each
successive triangle to have rational coordinates. The tree is supplied in a
parent-before-child numbering; extracting such a numbering from connectivity
is a separate finite graph operation.
-/

@[expose] public section

namespace ConvexUnfolding.RationalTreeDevelopment

open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity AffineNormalization

attribute [local instance] Semiring.natCast Ring.intCast

/-- Rational Gram data and a rational square root of its determinant. -/
structure MetricData where
  s : Rat
  p : Rat
  t : Rat
  delta : Rat

/-- A nonzero incoming edge and the exact doubled-area identity. -/
def ValidMetric (d : MetricData) : Prop :=
  d.s≠0 ∧ d.delta*d.delta=d.s*d.t-d.p*d.p

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The triangle has the three specified rational Gram entries. -/
def Realizes (q : Triangle K) (d : MetricData) : Prop :=
  sq (sub q.b q.a)=embed d.s ∧
  dot (sub q.b q.a) (sub q.c q.a)=embed d.p ∧
  sq (sub q.c q.a)=embed d.t

/-- One of the three stored corners, in its literal order. -/
def corner (q : Triangle K) (i : Fin 3) : Point K :=
  if i.val=0 then q.a else if i.val=1 then q.b else q.c

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- Canonical rational interpretation commutes with selecting a corner. -/
theorem corner_lift (q : Triangle Rat) (i : Fin 3) :
    corner (liftTriangle (K:=K) q) i = liftPoint (corner q i) := by
  simp only [corner, liftTriangle]
  split <;> simp_all
  split <;> simp_all

omit [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- A point map commutes with selecting a stored corner. -/
theorem corner_map (f : Point K → Point K) (q : Triangle K) (i : Fin 3) :
    corner (mapTriangle f q) i=f (corner q i) := by
  simp only [corner, mapTriangle]
  split <;> simp_all
  split <;> simp_all

/-- A field-valued third corner joined to two rational endpoints is rational
whenever the triangle's Gram data and doubled area are rational. -/
theorem third_corner_rational (a b : Point Rat) (c : Point K) (d : MetricData)
    (hv : ValidMetric d) (hm : Realizes ⟨liftPoint a, liftPoint b, c⟩ d) :
    ∃ qc : Point Rat, c=liftPoint qc := by
  obtain ⟨hs, ha⟩ := hv
  obtain ⟨hm1, hm2, hm3⟩ := hm
  have hsr : sq (sub b a)=d.s := by
    apply embed_injective (K:=K)
    rw [← lift_sq, lift_sub]
    exact hm1
  have hu : sub b a≠zero := by
    intro hz
    have hsq := (sq_zero_iff (sub b a)).mpr hz
    exact hs (hsr.symm.trans hsq)
  have hp : dot (liftPoint (sub b a)) (sub c (liftPoint a))=embed d.p := by
    rw [lift_sub]
    exact hm2
  have harea : d.delta*d.delta=sq (sub b a)*d.t-d.p*d.p := by
    rw [hsr]
    exact ha
  have hh := rational_hinge_complete (sub b a) (sub c (liftPoint a))
    d.p d.t d.delta hu hp hm3 harea
  rcases hh with hpos | hneg
  · refine ⟨add a (hinge (sub b a) (d.p/sq (sub b a)) (d.delta/sq (sub b a))), ?_⟩
    rw [lift_add, ← hpos]
    apply Prod.ext <;> unfold add sub <;> grind
  · refine ⟨add a (hinge (sub b a) (d.p/sq (sub b a)) (-d.delta/sq (sub b a))), ?_⟩
    rw [lift_add, ← hneg]
    apply Prod.ext <;> unfold add sub <;> grind

/-- Parent-before-child numbering, with the incoming hinge as child corners
`a,b` and any two specified stored corners of its parent. -/
def TreeGlued (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (q : Nat → Triangle K) : Prop :=
  ∀ i, 0<i → i<F → parent i<i ∧
    (q i).a=corner (q (parent i)) (left i) ∧
    (q i).b=corner (q (parent i)) (right i)

/-- Every corner in a rational-rooted finite tree development is rational.
The signs are inherited from the given development; they are not guessed. -/
theorem rational_rooted_tree (F : Nat) (parent : Nat → Nat)
    (left right : Nat → Fin 3) (q : Nat → Triangle K) (data : Nat → MetricData)
    (root : Triangle Rat) (hroot : q 0=liftTriangle root)
    (htree : TreeGlued F parent left right q)
    (hvalid : ∀ i, i<F → ValidMetric (data i))
    (hmetric : ∀ i, i<F → Realizes (q i) (data i)) :
    ∀ i, i<F → ∃ r : Triangle Rat, q i=liftTriangle r := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hz : i=0
    · subst i
      exact ⟨root, hroot⟩
    · have hip : 0<i := by omega
      obtain ⟨hp, hleft, hright⟩ := htree i hip hi
      obtain ⟨pr, hpr⟩ := ih (parent i) hp (by omega)
      have ha : (q i).a=liftPoint (corner pr (left i)) := by
        rw [hleft, hpr, corner_lift]
      have hb : (q i).b=liftPoint (corner pr (right i)) := by
        rw [hright, hpr, corner_lift]
      have hm : Realizes
          ⟨liftPoint (corner pr (left i)), liftPoint (corner pr (right i)), (q i).c⟩
          (data i) := by
        have hm := hmetric i hi
        unfold Realizes at hm ⊢
        simpa only [ha, hb] using hm
      obtain ⟨c, hc⟩ := third_corner_rational _ _ _ _ (hvalid i hi) hm
      refine ⟨⟨corner pr (left i), corner pr (right i), c⟩, ?_⟩
      cases hqi : q i
      simp_all [liftTriangle]

/-- The pointwise rational representations can be assembled into a finite
certificate layout. No real or irrational number is stored in that layout. -/
theorem rational_rooted_layout (F : Nat) (parent : Nat → Nat)
    (left right : Nat → Fin 3) (q : Nat → Triangle K) (data : Nat → MetricData)
    (root : Triangle Rat) (hroot : q 0=liftTriangle root)
    (htree : TreeGlued F parent left right q)
    (hvalid : ∀ i, i<F → ValidMetric (data i))
    (hmetric : ∀ i, i<F → Realizes (q i) (data i)) :
    ∃ r : Nat → Triangle Rat, ∀ i, i<F → q i=liftTriangle (r i) := by
  classical
  have h := rational_rooted_tree F parent left right q data root hroot htree hvalid hmetric
  let r := fun i => if hi : i<F then Classical.choose (h i hi) else root
  refine ⟨r, ?_⟩
  intro i hi
  dsimp [r]
  rw [dite_eq_left hi]
  exact Classical.choose_spec (h i hi)

/-- The rational embedding into Rat itself is literally the identity. -/
theorem embed_self (x : Rat) : embed (K:=Rat) x=x := by
  exact (Rat.mkRat_eq_div x.num x.den).symm.trans (Rat.mkRat_self x)

/-- Equality of embedded rational numbers is equality of their exact values. -/
theorem embed_eq_iff (a b : Rat) : embed (K:=K) a=embed b ↔ a=b :=
  ⟨embed_injective a b, fun h => congrArg (embed (K:=K)) h⟩

/-- Canonical interpretation is injective on rational planar points. -/
theorem liftPoint_injective (a b : Point Rat)
    (h : liftPoint (K:=K) a=liftPoint b) : a=b := by
  apply Prod.ext
  · exact embed_injective _ _ (congrArg Prod.fst h)
  · exact embed_injective _ _ (congrArg Prod.snd h)

/-- Canonical interpretation is injective on rational triangles. -/
theorem liftTriangle_injective (a b : Triangle Rat)
    (h : liftTriangle (K:=K) a=liftTriangle b) : a=b := by
  have ha := liftPoint_injective _ _ (congrArg Triangle.a h)
  have hb := liftPoint_injective _ _ (congrArg Triangle.b h)
  have hc := liftPoint_injective _ _ (congrArg Triangle.c h)
  cases a
  cases b
  simp_all [liftTriangle]

/-- Rational Gram equations hold exactly when their canonical field images hold. -/
theorem realizes_lift (r : Triangle Rat) (d : MetricData) :
    Realizes (liftTriangle (K:=K) r) d ↔ Realizes r d := by
  simp only [Realizes, liftTriangle, ← lift_sub, lift_sq, lift_dot,
    embed_eq_iff, embed_self]

/-- Normalization preserves all three Gram entries of every face. -/
theorem normalize_gram (s t q : Triangle K)
    (hd : orient s.a s.b s.c≠0) (hg : RootGram s t) :
    RootGram q (mapTriangle (normalize s t) q) := by
  apply sameGram_of_three_sides
  · exact normalize_squared_distance s t hd hg q.b q.a
  · exact normalize_squared_distance s t hd hg q.c q.a
  · have h := normalize_squared_distance s t hd hg q.b q.c
    have hleft : sub (sub (normalize s t q.b) (normalize s t q.a))
        (sub (normalize s t q.c) (normalize s t q.a)) =
        sub (normalize s t q.b) (normalize s t q.c) := by
      apply Prod.ext <;> unfold sub <;> grind
    have hright : sub (sub q.b q.a) (sub q.c q.a)=sub q.b q.c := by
      apply Prod.ext <;> unfold sub <;> grind
    change sq (sub (sub (normalize s t q.b) (normalize s t q.a))
      (sub (normalize s t q.c) (normalize s t q.a))) =
      sq (sub (sub q.b q.a) (sub q.c q.a))
    rw [hleft, hright]
    exact h

/-- An isometric root normalization preserves the prescribed rational face metrics. -/
theorem realizes_normalize (s t q : Triangle K) (d : MetricData)
    (hd : orient s.a s.b s.c≠0) (hg : RootGram s t)
    (hm : Realizes q d) : Realizes (mapTriangle (normalize s t) q) d := by
  obtain ⟨hs, hp, ht⟩ := normalize_gram s t q hd hg
  obtain ⟨hm1, hm2, hm3⟩ := hm
  exact ⟨hs.trans hm1, hp.trans hm2, ht.trans hm3⟩

/-- Applying one point map to all faces preserves their hinge identifications. -/
theorem tree_map (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (q : Nat → Triangle K) (f : Point K → Point K)
    (h : TreeGlued F parent left right q) :
    TreeGlued F parent left right (fun i => mapTriangle f (q i)) := by
  intro i hi hF
  obtain ⟨hp, ha, hb⟩ := h i hi hF
  refine ⟨hp, ?_, ?_⟩
  · change f (q i).a=corner (mapTriangle f (q (parent i))) (left i)
    rw [corner_map, ha]
  · change f (q i).b=corner (mapTriangle f (q (parent i))) (right i)
    rw [corner_map, hb]

/-- A rational layout inherits all hinge equalities from its field interpretation. -/
theorem tree_reflect (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (q : Nat → Triangle K) (r : Nat → Triangle Rat)
    (hr : ∀ i, i<F → q i=liftTriangle (r i))
    (h : TreeGlued F parent left right q) : TreeGlued F parent left right r := by
  intro i hi hF
  obtain ⟨hp, ha, hb⟩ := h i hi hF
  have hpF : parent i<F := by omega
  rw [hr i hF, hr (parent i) hpF, corner_lift] at ha hb
  exact ⟨hp, liftPoint_injective _ _ ha, liftPoint_injective _ _ hb⟩

/-- Interior disjointness for all distinct face indices in the finite layout. -/
def PairwiseDisjoint (F : Nat) (q : Nat → Triangle K) : Prop :=
  ∀ i j, i<F → j<F → i≠j → InteriorsDisjoint (q i) (q j)

/-- Positive rational barycentric points remain positive barycentric points in
any ordered field. This direction needs no rational-density theorem. -/
theorem interior_lift_forward (r : Triangle Rat) (p : Point Rat) (h : Interior r p) :
    Interior (liftTriangle (K:=K) r) (liftPoint p) := by
  obtain ⟨a, b, c, ha, hb, hc, hs, hp⟩ := h
  refine ⟨embed a, embed b, embed c, (embed_positive _).mpr ha,
    (embed_positive _).mpr hb, (embed_positive _).mpr hc, ?_, ?_⟩
  · rw [← embed_add, ← embed_add, hs]
    exact (Field.NormNum.ofNat_eq 1).symm
  · rw [hp]
    simp [liftPoint, liftTriangle, combination, embed_add, embed_mul]

/-- Field-valued interior disjointness implies exact rational interior disjointness. -/
theorem disjoint_reflect (s t : Triangle Rat)
    (h : InteriorsDisjoint (liftTriangle (K:=K) s) (liftTriangle t)) :
    InteriorsDisjoint s t := by
  intro p ⟨hs, ht⟩
  exact h (liftPoint p) ⟨interior_lift_forward s p hs, interior_lift_forward t p ht⟩

/-- Full rational completeness of a finite parent-ordered triangle development.
An explicit global isometry aligns its root with a prescribed rational triangle;
all normalized faces then have exact rational coordinates, the original hinge
tree, the same metrics, and disjoint positive-barycentric interiors. -/
theorem rational_development_complete (F : Nat) (hF : 0<F)
    (parent : Nat → Nat) (left right : Nat → Fin 3)
    (q : Nat → Triangle K) (data : Nat → MetricData) (root : Triangle Rat)
    (hd : orient (q 0).a (q 0).b (q 0).c≠0)
    (hg : RootGram (q 0) (liftTriangle root))
    (htree : TreeGlued F parent left right q)
    (hvalid : ∀ i, i<F → ValidMetric (data i))
    (hmetric : ∀ i, i<F → Realizes (q i) (data i))
    (hdisjoint : PairwiseDisjoint F q) :
    ∃ r : Nat → Triangle Rat, r 0=root ∧ TreeGlued F parent left right r ∧
      (∀ i, i<F → Realizes (r i) (data i)) ∧ PairwiseDisjoint F r ∧
      (∀ i, i<F → mapTriangle (normalize (q 0) (liftTriangle root)) (q i)=
        liftTriangle (r i)) := by
  let f := normalize (q 0) (liftTriangle (K:=K) root)
  let q' := fun i => mapTriangle f (q i)
  have hroot : q' 0=liftTriangle root := normalize_root _ _ hd hg
  have htree' : TreeGlued F parent left right q' := tree_map F parent left right q f htree
  have hmetric' : ∀ i, i<F → Realizes (q' i) (data i) := by
    intro i hi
    exact realizes_normalize _ _ _ _ hd hg (hmetric i hi)
  obtain ⟨r, hr⟩ := rational_rooted_layout F parent left right q' data root
    hroot htree' hvalid hmetric'
  refine ⟨r, ?_, tree_reflect F parent left right q' r hr htree', ?_, ?_, hr⟩
  · apply liftTriangle_injective (K:=K)
    exact (hr 0 hF).symm.trans hroot
  · intro i hi
    apply (realizes_lift (K:=K) (r i) (data i)).mp
    rw [← hr i hi]
    exact hmetric' i hi
  · intro i j hi hj hij
    apply disjoint_reflect (K:=K)
    rw [← hr i hi, ← hr j hj]
    exact (normalize_disjoint (q 0) (liftTriangle root) (q i) (q j) hd hg).mpr
      (hdisjoint i j hi hj hij)

end ConvexUnfolding.RationalTreeDevelopment
