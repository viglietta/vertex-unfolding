module

public import ConvexUnfolding.Development.RationalTreeDevelopment

/-!
# Orientation-independent rational development certificates

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Only the checker temporarily orders each triangle counterclockwise. The stored
corners, hinge identifications and geometric metric data remain unchanged.
-/

@[expose] public section

namespace ConvexUnfolding.RationalDevelopmentCertificate

open Lean.Grind Std TriangleSemantics TriangleDecision RationalTriangleTransfer
  PlaneRigidity AffineNormalization RationalTreeDevelopment

attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Nonzero signed area, with either orientation allowed. -/
def Nondegenerate (q : Triangle K) : Prop := orient q.a q.b q.c≠0

/-- Exchange the second and third stored corners. -/
def swap (q : Triangle K) : Triangle K := ⟨q.a,q.c,q.b⟩

/-- Swapping the two side vectors reverses the signed area. -/
theorem orient_swap (q : Triangle K) : orient (swap q).a (swap q).b (swap q).c=
    -orient q.a q.b q.c := by
  unfold swap orient
  grind

/-- A corner permutation does not alter the positive barycentric interior. -/
theorem interior_swap (q : Triangle K) (p : Point K) : Interior (swap q) p ↔ Interior q p := by
  constructor
  · intro ⟨a,b,c,ha,hb,hc,hs,hp⟩
    refine ⟨a,c,b,ha,hc,hb,?_,?_⟩
    · grind
    · rw [hp]
      apply Prod.ext <;> unfold combination swap <;> grind
  · intro ⟨a,b,c,ha,hb,hc,hs,hp⟩
    refine ⟨a,c,b,ha,hc,hb,?_,?_⟩
    · grind
    · rw [hp]
      apply Prod.ext <;> unfold combination swap <;> grind

variable [DecidableLT K] [DecidableEq K]

/-- The checker uses counterclockwise order without changing any triangle set. -/
def positiveOrder (q : Triangle K) : Triangle K :=
  if 0<orient q.a q.b q.c then q else swap q

/-- The reordered triangle is counterclockwise precisely when it is nondegenerate. -/
theorem positiveOrder_counterclockwise (q : Triangle K) :
    Counterclockwise (positiveOrder q) ↔ Nondegenerate q := by
  unfold positiveOrder Nondegenerate
  split
  · unfold Counterclockwise
    grind
  · unfold Counterclockwise
    rw [orient_swap]
    grind

/-- Reordering preserves and reflects the actual barycentric interior. -/
theorem positiveOrder_interior (q : Triangle K) (p : Point K) :
    Interior (positiveOrder q) p ↔ Interior q p := by
  unfold positiveOrder
  split
  · rfl
  · exact interior_swap q p

/-- Reordering both triangles preserves and reflects interior disjointness. -/
theorem positiveOrder_disjoint (s t : Triangle K) :
    InteriorsDisjoint (positiveOrder s) (positiveOrder t) ↔ InteriorsDisjoint s t := by
  simp only [InteriorsDisjoint, positiveOrder_interior]

/-- A complete pair checker allowing either original corner orientation. -/
def checkPair (s t : Triangle K) : Bool := validDisjoint (positiveOrder s) (positiveOrder t)

/-- The orientation-independent pair checker rejects degeneracy and accepts
exactly the pairs with disjoint positive-barycentric interiors. -/
theorem checkPair_correct (s t : Triangle K) :
    checkPair s t=true ↔ Nondegenerate s ∧ Nondegenerate t ∧ InteriorsDisjoint s t := by
  rw [checkPair, validDisjoint_correct, positiveOrder_counterclockwise,
    positiveOrder_counterclockwise, positiveOrder_disjoint]

/-- Corner exchange commutes with canonical interpretation. -/
theorem swap_lift (q : Triangle Rat) : swap (liftTriangle (K:=K) q)=liftTriangle (swap q) := rfl

/-- The actual rational sign determines the same corner order in every ordered field. -/
theorem positiveOrder_lift (q : Triangle Rat) :
    positiveOrder (liftTriangle (K:=K) q)=liftTriangle (positiveOrder q) := by
  simp only [positiveOrder, liftTriangle, orient_lift, embed_positive]
  split <;> rfl

/-- Pair checking is unchanged by interpreting rational coordinates in a field. -/
theorem checkPair_lift (s t : Triangle Rat) :
    checkPair (liftTriangle (K:=K) s) (liftTriangle t)=checkPair s t := by
  rw [checkPair, positiveOrder_lift, positiveOrder_lift, validDisjoint_lift]
  rfl

omit [DecidableLT K] [DecidableEq K] in
/-- Exact rational pair checking is equivalent to geometric disjointness in
any ordered field, with either original orientation and no density assumption. -/
theorem rational_pair_certificate (s t : Triangle Rat) :
    checkPair s t=true ↔ Nondegenerate (liftTriangle (K:=K) s) ∧
      Nondegenerate (liftTriangle (K:=K) t) ∧
      InteriorsDisjoint (liftTriangle (K:=K) s) (liftTriangle t) := by
  classical
  rw [← checkPair_lift (K:=K), checkPair_correct]

/-- Exact signed-area equality decides whether the stored triangle degenerates. -/
instance nondegenerateDecidable (q : Triangle K) : Decidable (Nondegenerate q) :=
  inferInstanceAs (Decidable (orient q.a q.b q.c≠0))

/-- The finite checker examines every face for degeneracy and every distinct pair. -/
def checkLayout (F : Nat) (q : Nat → Triangle K) : Bool :=
  (List.range F).all fun i => decide (Nondegenerate (q i)) &&
    (List.range F).all fun j => decide (i=j) || checkPair (q i) (q j)

/-- The finite Boolean layout check exactly expresses nondegenerate faces with
pairwise disjoint interiors. It places no restriction on boundary contacts. -/
theorem checkLayout_correct (F : Nat) (q : Nat → Triangle K) :
    checkLayout F q=true ↔ (∀i, i<F → Nondegenerate (q i)) ∧ PairwiseDisjoint F q := by
  simp only [checkLayout, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, checkPair_correct]
  constructor
  · intro h
    refine ⟨fun i hi => (h i hi).1, ?_⟩
    intro i j hi hj hij
    rcases (h i hi).2 j hj with he | hh
    · exact False.elim (hij he)
    · exact hh.2.2
  · intro ⟨hn, hd⟩ i hi
    refine ⟨hn i hi, ?_⟩
    intro j hj
    by_cases he : i=j
    · exact Or.inl he
    · exact Or.inr ⟨hn i hi, hn j hj, hd i j hi hj he⟩

omit [DecidableLT K] [DecidableEq K] in
/-- Nonzero rational doubled area ensures nondegeneracy for any triangle
realizing the corresponding rational Gram data. -/
theorem metric_nondegenerate (q : Triangle K) (d : MetricData)
    (hv : ValidMetric d) (hdelta : d.delta≠0) (hm : Realizes q d) : Nondegenerate q := by
  obtain ⟨hs, ha⟩ := hv
  obtain ⟨hm1,hm2,hm3⟩ := hm
  have hl := lagrange (sub q.b q.a) (sub q.c q.a)
  have he : embed (K:=K) (d.delta*d.delta)=
      sq (sub q.b q.a)*sq (sub q.c q.a)-
      dot (sub q.b q.a) (sub q.c q.a)*dot (sub q.b q.a) (sub q.c q.a) := by
    rw [hm1, hm2, hm3, ← embed_mul, ← embed_mul, ← embed_sub, ha]
  intro hz
  have hz' : det (sub q.b q.a) (sub q.c q.a)=0 := hz
  have hzero : embed (K:=K) (d.delta*d.delta)=0 := by grind
  have hrat := (embed_eq_zero (K:=K) (d.delta*d.delta)).mp hzero
  grind

omit [DecidableLT K] [DecidableEq K] in
/-- Every nonoverlapping parent-ordered development with rational Gram and
area data has a rational finite layout accepted by the exact Boolean checker.
This is a geometric certificate-existence theorem, not a machine-time or NP theorem. -/
theorem rational_development_certificate (F : Nat) (hF : 0<F)
    (parent : Nat → Nat) (left right : Nat → Fin 3)
    (q : Nat → Triangle K) (data : Nat → MetricData) (root : Triangle Rat)
    (hd : orient (q 0).a (q 0).b (q 0).c≠0)
    (hg : RootGram (q 0) (liftTriangle root))
    (htree : TreeGlued F parent left right q)
    (hvalid : ∀i, i<F → ValidMetric (data i))
    (hdelta : ∀i, i<F → (data i).delta≠0)
    (hmetric : ∀i, i<F → Realizes (q i) (data i))
    (hdisjoint : PairwiseDisjoint F q) :
    ∃r : Nat → Triangle Rat, r 0=root ∧ TreeGlued F parent left right r ∧
      (∀i, i<F → Realizes (r i) (data i)) ∧ checkLayout F r=true ∧
      (∀i, i<F → mapTriangle (normalize (q 0) (liftTriangle root)) (q i)=
        liftTriangle (r i)) := by
  obtain ⟨r,hr0,ht,hm,hdj,himage⟩ := rational_development_complete F hF parent left right
    q data root hd hg htree hvalid hmetric hdisjoint
  refine ⟨r,hr0,ht,hm,?_,himage⟩
  apply (checkLayout_correct F r).mpr
  refine ⟨?_,hdj⟩
  intro i hi
  exact metric_nondegenerate (r i) (data i) (hvalid i hi) (hdelta i hi) (hm i hi)

end ConvexUnfolding.RationalDevelopmentCertificate
