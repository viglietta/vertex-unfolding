module

public import ConvexUnfolding.Development.RationalDevelopmentCertificate
public import ConvexUnfolding.Development.RationalPlane

/-!
# Rational spatial triangles admit rational development certificates

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

This bridge uses the actual rational three-dimensional input coordinates and
rational doubled areas. It constructs the root by the proven rational
Householder map at physical scale; no equal-Gram root is assumed as an oracle.
-/

@[expose] public section

namespace ConvexUnfolding.SpatialDevelopmentCertificate

open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity
  AffineNormalization RationalTreeDevelopment RationalDevelopmentCertificate

attribute [local instance] Semiring.natCast Ring.intCast

/-- A spatial triangle with three actual rational vertices. -/
structure SpatialTriangle where
  a : RationalArea.Q3
  b : RationalArea.Q3
  c : RationalArea.Q3

/-- The first rational side vector from the stored first vertex. -/
def sideU (q : SpatialTriangle) : RationalArea.Q3 := RationalArea.sub3 q.b q.a

/-- The second rational side vector from the stored first vertex. -/
def sideV (q : SpatialTriangle) : RationalArea.Q3 := RationalArea.sub3 q.c q.a

/-- A nonzero exact rational doubled area, validated by a squared identity. -/
def AreaCertificate (q : SpatialTriangle) (delta : Rat) : Prop :=
  delta≠0 ∧ delta*delta=RationalArea.sq3 (RationalArea.cross3 (sideU q) (sideV q))

/-- Gram data calculated directly from the rational spatial coordinates. -/
def spatialData (q : SpatialTriangle) (delta : Rat) : MetricData :=
  ⟨RationalArea.sq3 (sideU q), RationalArea.dot3 (sideU q) (sideV q),
    RationalArea.sq3 (sideV q), delta⟩

/-- The exact area certificate validates the computed Gram determinant and
ensures that the incoming edge has nonzero squared length. -/
theorem spatialData_valid (q : SpatialTriangle) (delta : Rat)
    (h : AreaCertificate q delta) : ValidMetric (spatialData q delta) := by
  obtain ⟨hd,ha⟩ := h
  have hl := RationalArea.cross3_sq (sideU q) (sideV q)
  have hg : delta*delta=RationalArea.sq3 (sideU q)*RationalArea.sq3 (sideV q)-
      RationalArea.dot3 (sideU q) (sideV q)*RationalArea.dot3 (sideU q) (sideV q) := ha.trans hl
  refine ⟨?_,hg⟩
  change RationalArea.sq3 (sideU q)≠0
  intro hz
  have hdp := square_nonnegative delta
  have hpp := square_nonnegative (RationalArea.dot3 (sideU q) (sideV q))
  have hsum : delta*delta+
      RationalArea.dot3 (sideU q) (sideV q)*RationalArea.dot3 (sideU q) (sideV q)=0 := by grind
  have hdz : delta*delta=0 := by grind
  rcases Field.of_mul_eq_zero hdz with hzero | hzero <;> exact hd hzero

/-- Reuse the same rational pair coordinates as the semantic planar library. -/
def pointOfQ2 (p : RationalArea.Q2) : Point Rat := (p.x,p.y)

/-- The explicit rational root triangle in the original physical metric. -/
def spatialRoot (q : SpatialTriangle) (delta : Rat) : Triangle Rat :=
  let n := RationalArea.rationalNormal (sideU q) (sideV q) delta
  ⟨zero, pointOfQ2 (RationalArea.plane2 n (sideU q)),
    pointOfQ2 (RationalArea.plane2 n (sideV q))⟩

/-- The planar representations use exactly the same scalar product. -/
theorem pointOfQ2_dot (u v : RationalArea.Q2) :
    dot (pointOfQ2 u) (pointOfQ2 v)=RationalArea.dot2 u v := rfl

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Subtracting the coordinate origin leaves a vector unchanged. -/
theorem sub_zero_point (p : Point K) : sub p zero=p := by
  apply Prod.ext <;> unfold sub zero <;> grind

/-- The constructed physical-scale rational root realizes the input Gram matrix. -/
theorem spatialRoot_realizes (q : SpatialTriangle) (delta : Rat)
    (h : AreaCertificate q delta) : Realizes (spatialRoot q delta) (spatialData q delta) := by
  obtain ⟨hd,ha⟩ := h
  have hn := RationalArea.rationalNormal_unit (sideU q) (sideV q) delta hd ha
  have hu := RationalArea.rationalNormal_left (sideU q) (sideV q) delta
  have hv := RationalArea.rationalNormal_right (sideU q) (sideV q) delta
  have hs := RationalArea.plane2_dot _ (sideU q) (sideU q) hn hu hu
  have hp := RationalArea.plane2_dot _ (sideU q) (sideV q) hn hu hv
  have ht := RationalArea.plane2_dot _ (sideV q) (sideV q) hn hv hv
  unfold Realizes spatialRoot spatialData
  simp only [sub_zero_point, embed_self]
  exact ⟨hs,hp,ht⟩

/-- The third squared side is the polarization of the two side vectors. -/
theorem triangle_third_sq (q : Triangle K) :
    sq (sub q.b q.c)=sq (sub q.b q.a)+sq (sub q.c q.a)-
      2*dot (sub q.b q.a) (sub q.c q.a) := by
  unfold sq sub dot
  grind

/-- A development face preserves the three ordinary squared side lengths of
the rational spatial triangle. No area or orientation equation is imposed here. -/
def Develops (q : Triangle K) (s : SpatialTriangle) : Prop :=
  sq (sub q.b q.a)=embed (RationalArea.sq3 (sideU s)) ∧
  sq (sub q.c q.a)=embed (RationalArea.sq3 (sideV s)) ∧
  sq (sub q.b q.c)=embed (RationalArea.sq3 (RationalArea.sub3 (sideU s) (sideV s)))

/-- The three genuine metric equations entail the computed rational Gram data. -/
theorem develops_realizes (q : Triangle K) (s : SpatialTriangle) (delta : Rat)
    (h : Develops q s) : Realizes q (spatialData s delta) := by
  obtain ⟨hs,ht,hw⟩ := h
  have hpol := triangle_third_sq q
  have hsp := RationalArea.sq3_sub (sideU s) (sideV s)
  have hcast : embed (K:=K) (RationalArea.sq3 (RationalArea.sub3 (sideU s) (sideV s))) =
      embed (RationalArea.sq3 (sideU s))+embed (RationalArea.sq3 (sideV s))-
      2*embed (RationalArea.dot3 (sideU s) (sideV s)) := by
    rw [hsp, embed_sub, embed_add, embed_mul]
    have htwo : embed (K:=K) (2 : Rat)=(2 : K) :=
      (Field.NormNum.ofNat_eq (α:=K) 2).symm
    rw [htwo]
  refine ⟨hs,?_,ht⟩
  change dot (sub q.b q.a) (sub q.c q.a)=embed (RationalArea.dot3 (sideU s) (sideV s))
  grind

/-- Two realizations of the same rational Gram data agree in their Gram matrix. -/
theorem realizes_rootGram (s t : Triangle K) (d : MetricData)
    (hs : Realizes s d) (ht : Realizes t d) : RootGram s t :=
  ⟨ht.1.trans hs.1.symm, ht.2.1.trans hs.2.1.symm, ht.2.2.trans hs.2.2.symm⟩

/-- Any parent-ordered nonoverlapping development of rational spatial triangles
with rational nonzero areas has an exact rational certificate accepted by the
finite checker. The root is explicitly constructed at physical scale. -/
theorem spatial_development_certificate (F : Nat) (hF : 0<F)
    (parent : Nat → Nat) (left right : Nat → Fin 3)
    (faces : Nat → SpatialTriangle) (delta : Nat → Rat) (q : Nat → Triangle K)
    (harea : ∀i, i<F → AreaCertificate (faces i) (delta i))
    (hmetric : ∀i, i<F → Develops (q i) (faces i))
    (htree : TreeGlued F parent left right q) (hdisjoint : PairwiseDisjoint F q) :
    ∃r : Nat → Triangle Rat, r 0=spatialRoot (faces 0) (delta 0) ∧
      TreeGlued F parent left right r ∧
      (∀i, i<F → Realizes (r i) (spatialData (faces i) (delta i))) ∧
      checkLayout F r=true ∧
      (∀i, i<F → mapTriangle
        (normalize (q 0) (liftTriangle (spatialRoot (faces 0) (delta 0)))) (q i)=
        liftTriangle (r i)) := by
  have hv : ∀i, i<F → ValidMetric (spatialData (faces i) (delta i)) :=
    fun i hi => spatialData_valid (faces i) (delta i) (harea i hi)
  have hm : ∀i, i<F → Realizes (q i) (spatialData (faces i) (delta i)) :=
    fun i hi => develops_realizes (q i) (faces i) (delta i) (hmetric i hi)
  have hd : orient (q 0).a (q 0).b (q 0).c≠0 :=
    metric_nondegenerate (q 0) (spatialData (faces 0) (delta 0))
      (hv 0 hF) (harea 0 hF).1 (hm 0 hF)
  have hr := (realizes_lift (K:=K) (spatialRoot (faces 0) (delta 0))
    (spatialData (faces 0) (delta 0))).mpr
    (spatialRoot_realizes (faces 0) (delta 0) (harea 0 hF))
  exact rational_development_certificate F hF parent left right q
    (fun i => spatialData (faces i) (delta i)) (spatialRoot (faces 0) (delta 0))
    hd (realizes_rootGram _ _ _ (hm 0 hF) hr) htree hv
    (fun i hi => (harea i hi).1) hm hdisjoint

end ConvexUnfolding.SpatialDevelopmentCertificate
