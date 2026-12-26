module

public import ConvexUnfolding.Input.SpatialInputBounds

/-!
# Bounded exact certificates for connected nonoverlapping developments

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

This module checks actual rational area identities, all three face metrics,
short actual hinge paths, and nonoverlap. It proves geometric soundness over
any ordered field and certificate existence with an explicit input-height
bound. Binary parsing and a machine running-time proof remain separate.
-/

@[expose] public section

namespace ConvexUnfolding.BoundedDevelopmentCertificate

open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity
  AffineNormalization RationalTreeDevelopment RationalDevelopmentCertificate
  SpatialDevelopmentCertificate ConnectedDevelopment FiniteReachability FieldExtensionCertificate
  RationalArea EncodedAttachment EncodedPathDevelopment RationalHeight RootEncoding SpatialInputBounds

/-- Execute the exact nonzero rational doubled-area identity for one spatial face. -/
def checkArea (s : SpatialTriangle) (delta : Rat) : Bool :=
  decide (delta≠0) && decide (delta*delta=sq3 (cross3 (sideU s) (sideV s)))

/-- The executable area test has its literal geometric arithmetic meaning. -/
theorem checkArea_correct (s : SpatialTriangle) (delta : Rat) :
    checkArea s delta=true ↔ AreaCertificate s delta := by
  simp only [checkArea,Bool.and_eq_true,decide_eq_true_eq,AreaCertificate]

/-- Execute the three ordinary squared-side-length checks of a rational development face. -/
def checkMetrics (q : Triangle Rat) (s : SpatialTriangle) : Bool := by
  letI : Decidable (Develops q s) := by unfold Develops; infer_instance
  exact decide (Develops q s)

/-- No metric correctness oracle is hidden in the finite Boolean face test. -/
theorem checkMetrics_correct (q : Triangle Rat) (s : SpatialTriangle) :
    checkMetrics q s=true ↔ Develops q s := by
  simp only [checkMetrics,decide_eq_true_eq]

/-- The finite rational development checker combines exact face validity and
metrics, explicit short hinge paths, and the complete interior-disjointness check. -/
def checkDevelopment (F : Nat) (faces : Nat → SpatialTriangle) (delta : Nat → Rat)
    (q : Nat → Triangle Rat) (paths : Nat → List Nat) : Bool :=
  (List.range F).all (fun i => checkArea (faces i) (delta i) && checkMetrics (q i) (faces i)) &&
    checkConnectivity F faces q paths && checkLayout F q

/-- Exact decomposition of the executable development check. -/
theorem checkDevelopment_correct (F : Nat) (faces : Nat → SpatialTriangle) (delta : Nat → Rat)
    (q : Nat → Triangle Rat) (paths : Nat → List Nat) :
    checkDevelopment F faces delta q paths=true ↔
      (∀i, i<F → AreaCertificate (faces i) (delta i) ∧ Develops (q i) (faces i)) ∧
      checkConnectivity F faces q paths=true ∧ checkLayout F q=true := by
  simp only [checkDevelopment,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    checkArea_correct,checkMetrics_correct]
  exact and_assoc

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Every accepted finite rational development certificate is geometrically
sound over any actual ordered field, including all field-valued overlap points. -/
theorem checkDevelopment_sound (F : Nat) (faces : Nat → SpatialTriangle) (delta : Nat → Rat)
    (q : Nat → Triangle Rat) (paths : Nat → List Nat)
    (h : checkDevelopment F faces delta q paths=true) :
    (∀i, i<F → AreaCertificate (faces i) (delta i)) ∧
      Connected F faces (fun i => liftTriangle (K:=K) (q i)) ∧
      (∀i, i<F → Develops (liftTriangle (K:=K) (q i)) (faces i)) ∧
      PairwiseDisjoint F (fun i => liftTriangle (K:=K) (q i)) := by
  obtain ⟨hf,hc,hl⟩ := (checkDevelopment_correct F faces delta q paths).mp h
  exact ⟨fun i hi => (hf i hi).1,
    rational_certificate_sound F faces q (checkConnectivity_sound F faces q paths hc)
      (fun i hi => (hf i hi).2) hl⟩

/-- Full bounded-certificate existence from an actual connected nonoverlapping
development. The only size hypotheses concern the supplied spatial rationals.
Neither a short path, an encoded root, nor bounded attachment coefficients are assumed. -/
theorem bounded_development_certificate (F : Nat) (hF : 0<F) (B : Nat)
    (faces : Nat → SpatialTriangle) (delta : Nat → Rat) (q : Nat → Triangle K)
    (hs : ∀i, i<F → SpatialHeight B (faces i))
    (hd : ∀i, i<F → Height B (delta i))
    (harea : ∀i, i<F → AreaCertificate (faces i) (delta i))
    (hm : ∀i, i<F → Develops (q i) (faces i))
    (hc : Connected F faces q) (hn : PairwiseDisjoint F q) :
    ∃out : Nat → RationalTriangle, ∃paths : Nat → List Nat,
      checkDevelopment F faces delta (fun i => decodeTriangle (out i)) paths=true ∧
      (∀i, i<F → (out i).Bounded (2^(certificateExponent F B))) ∧
      decodeTriangle (out 0)=spatialRoot (faces 0) (delta 0) ∧
      (∀i, i<F → mapTriangle
        (normalize (q 0) (liftTriangle (spatialRoot (faces 0) (delta 0)))) (q i)=
        liftTriangle (decodeTriangle (out i))) := by
  classical
  obtain ⟨r,hr0,hcr,hmr,hcheck,himage⟩ := connected_development_certificate
    F hF faces delta q harea hm hc hn
  have he : ∀i, i<F → ∃out : RationalTriangle, decodeTriangle out=r i ∧
      out.Bounded (2^(certificateExponent F B)) := by
    intro i hi
    exact connected_input_encoding F hF B faces delta r hs hd harea hmr hcr hr0 i hi
  let out := fun i => if hi : i<F then Classical.choose (he i hi) else encodeTriangle (r i)
  have hdecode : ∀i, decodeTriangle (out i)=r i := by
    intro i
    by_cases hi : i<F
    · dsimp only [out]
      rw [dite_eq_left hi]
      exact (Classical.choose_spec (he i hi)).1
    · dsimp only [out]
      rw [dite_eq_right hi]
      exact decode_encodeTriangle (r i)
  have hfun : (fun i => decodeTriangle (out i))=r := funext hdecode
  obtain ⟨paths,hpaths⟩ := checkConnectivity_complete F hF faces r hcr
  refine ⟨out,paths,?_,?_,(hdecode 0).trans hr0,?_⟩
  · rw [hfun]
    exact (checkDevelopment_correct F faces delta r paths).mpr
      ⟨fun i hi => ⟨harea i hi,hmr i hi⟩,hpaths,hcheck⟩
  · intro i hi
    dsimp only [out]
    rw [dite_eq_left hi]
    exact (Classical.choose_spec (he i hi)).2
  · intro i hi
    rw [hdecode]
    exact himage i hi

/-- A common integer bound gives an actual binary magnitude bound for all seven
stored integers of one triangle (one denominator and six coordinate numerators). -/
theorem triangle_magnitude_bits {E : Nat} {t : RationalTriangle} (h : t.Bounded (2^E)) :
    IntegerFeasibility.magnitudeBits (t.denominator : Int)≤E+1 ∧
      ∀i, IntegerFeasibility.magnitudeBits (t.numerator i).1≤E+1 ∧
        IntegerFeasibility.magnitudeBits (t.numerator i).2≤E+1 := by
  refine ⟨IntegerFeasibility.magnitudeBits_of_bound _ _ ?_,?_⟩
  · simpa only [Int.natAbs_natCast] using h.1
  · intro i
    exact ⟨IntegerFeasibility.magnitudeBits_of_bound _ _ (h.2 i).1,
      IntegerFeasibility.magnitudeBits_of_bound _ _ (h.2 i).2⟩

/-- Seven stored magnitudes, before any self-delimiting word-encoding overhead. -/
def triangleMagnitudeBits (t : RationalTriangle) : Nat :=
  IntegerFeasibility.magnitudeBits (t.denominator : Int) +
  IntegerFeasibility.magnitudeBits (t.numerator 0).1+
  IntegerFeasibility.magnitudeBits (t.numerator 0).2+
  IntegerFeasibility.magnitudeBits (t.numerator 1).1+
  IntegerFeasibility.magnitudeBits (t.numerator 1).2+
  IntegerFeasibility.magnitudeBits (t.numerator 2).1+
  IntegerFeasibility.magnitudeBits (t.numerator 2).2

/-- The sum of all seven magnitude lengths is bounded by `7(E+1)`. -/
theorem triangleMagnitudeBits_bound {E : Nat} {t : RationalTriangle}
    (h : t.Bounded (2^E)) : triangleMagnitudeBits t≤7*(E+1) := by
  have hb := triangle_magnitude_bits h
  have h0 := hb.2 0
  have h1 := hb.2 1
  have h2 := hb.2 2
  unfold triangleMagnitudeBits
  omega

/-- All stored coordinate magnitudes have total length at most `7F(E+1)`;
the separately checked connectivity paths contain at most F² bounded face indices. -/
theorem accepted_certificate_size (F B : Nat) (faces : Nat → SpatialTriangle) (delta : Nat → Rat)
    (out : Nat → RationalTriangle) (paths : Nat → List Nat)
    (hcheck : checkDevelopment F faces delta (fun i => decodeTriangle (out i)) paths=true)
    (hb : ∀i, i<F → (out i).Bounded (2^(certificateExponent F B))) :
    ((List.range F).map (fun i => triangleMagnitudeBits (out i))).sum≤
        F*(7*(certificateExponent F B+1)) ∧
      ((List.range F).map (fun i => (paths i).length)).sum≤F*F ∧
      (∀i, i<F → ∀j∈paths i, j<F) := by
  have hc := ((checkDevelopment_correct F faces delta (fun i => decodeTriangle (out i)) paths).mp hcheck).2.1
  refine ⟨?_,checkConnectivity_size F faces (fun i => decodeTriangle (out i)) paths hc⟩
  have hsum := sum_map_bounded (List.range F) (fun i => triangleMagnitudeBits (out i))
    (7*(certificateExponent F B+1)) (fun i hi => triangleMagnitudeBits_bound (hb i (List.mem_range.mp hi)))
  simpa only [List.length_range] using hsum

end ConvexUnfolding.BoundedDevelopmentCertificate
