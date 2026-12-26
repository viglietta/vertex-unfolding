module

public import ConvexUnfolding.Development.DeterministicTreeChecker

/-!
# Physical metrics of every deterministic candidate

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The deterministic hinge formula always preserves the input physical metrics
and designated hinges on valid parent-ordered input. In particular, the result
does not assume nonoverlap or final checker acceptance. This supplies the
geometric invariant needed to bound rejected overlapping candidates as well.
-/

@[expose] public section

namespace ConvexUnfolding.TargetRuntime.CandidateGeometry

open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity
  AffineNormalization RationalTreeDevelopment RationalDevelopmentCertificate
  SpatialDevelopmentCertificate ConnectedDevelopment CanonicalTreeUnfolding
  DeterministicTreeChecker EncodedAttachment

attribute [local instance] Semiring.natCast Ring.intCast

/-- The selected sign of the local perpendicular coefficient has no effect
on its squared value. No separation premise is needed. -/
theorem oppositeTip_realizes (a b p : Point Rat) (d : MetricData)
    (hv : ValidMetric d) (hs : sq (sub b a)=d.s) :
    Realizes (⟨a,b,oppositeTip a b p d.p (positiveDelta d.delta)⟩ : Triangle Rat) d := by
  let z := if 0<orient a b p then -(positiveDelta d.delta) else positiveDelta d.delta
  have hz : z*z=d.delta*d.delta := by
    dsimp [z]
    split <;> have h := positiveDelta_square d.delta <;> grind
  have htip : sub (oppositeTip a b p d.p (positiveDelta d.delta)) a =
      hinge (sub b a) (d.p/d.s) (z/d.s) := by
    simp only [oppositeTip,hs]
    apply Prod.ext <;> simp only [add,sub] <;> grind
  have hd : dot (sub b a) (hinge (sub b a) (d.p/d.s) (z/d.s)) =
      (d.p/d.s)*sq (sub b a) := by
    simp only [sq,dot,hinge]
    grind
  have ht := hinge_dot (sub b a) (d.p/d.s) (z/d.s) (d.p/d.s) (z/d.s)
  change sq (hinge (sub b a) (d.p/d.s) (z/d.s)) =
    ((d.p/d.s)*(d.p/d.s)+(z/d.s)*(z/d.s))*sq (sub b a) at ht
  rw [hs] at hd ht
  obtain ⟨h0,hgram⟩ := hv
  refine ⟨?_,?_,?_⟩
  · simpa only [embed_self] using hs
  · change dot (sub b a) (sub (oppositeTip a b p d.p (positiveDelta d.delta)) a)=embed d.p
    rw [embed_self,htip,hd]
    grind
  · change sq (sub (oppositeTip a b p d.p (positiveDelta d.delta)) a)=embed d.t
    rw [embed_self,htip,ht]
    grind

/-- The actual child constructor preserves its full Gram data when its
incoming edge has the physical input length. -/
theorem placeChild_realizes (q : Triangle Rat) (l r : Fin 3) (d : MetricData)
    (hv : ValidMetric d) (hs : sq (sub (corner q r) (corner q l))=d.s) :
    Realizes (placeChild q l r d) d :=
  oppositeTip_realizes (corner q l) (corner q r) (corner q (remaining l r)) d hv hs

/-- The three physical side equations also identify every ordered pair of
local corner labels, including repeated labels. -/
theorem develops_corner_distance (q : Triangle Rat) (s : SpatialTriangle)
    (h : Develops q s) (l r : Fin 3) :
    sq (sub (corner q r) (corner q l))=
      RationalArea.sq3 (RationalArea.sub3 (spatialCorner s r) (spatialCorner s l)) := by
  obtain ⟨hab,hac,hbc⟩ := h
  simp only [embed_self] at hab hac hbc
  rcases fin3_cases l with rfl | rfl | rfl <;>
    rcases fin3_cases r with rfl | rfl | rfl
  all_goals
    simp [corner,spatialCorner]
    simp only [sideU,sideV,RationalArea.sq3,RationalArea.dot3,RationalArea.sub3,
      sq,dot,sub] at *
    grind

/-- Once an index has been processed, no later prefix changes it. -/
theorem prefix_stable (root : Triangle Rat) (parents : Nat → Nat)
    (ls rs : Nat → Fin 3) (data : Nat → MetricData)
    (n k i : Nat) (hi : i≤n) (hn : n≤k) :
    canonicalPrefix root parents ls rs data k i =
      canonicalPrefix root parents ls rs data n i := by
  induction k generalizing n with
  | zero =>
    have hn0 : n=0 := by omega
    subst n
    rfl
  | succ k ih =>
    by_cases he : n=k+1
    · subst n
      rfl
    · have hn' : n≤k := by omega
      have hi' : i≠k+1 := by omega
      simp only [canonicalPrefix,ite_eq_right hi']
      exact ih n hi hn'

/-- Unprocessed positions retain the literal root default. -/
theorem prefix_unprocessed (root : Triangle Rat) (parents : Nat → Nat)
    (ls rs : Nat → Fin 3) (data : Nat → MetricData)
    (n i : Nat) (hi : n<i) : canonicalPrefix root parents ls rs data n i=root := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hne : i≠n+1 := by omega
    simp only [canonicalPrefix,ite_eq_right hne]
    exact ih (by omega)

/-- The root remains unchanged through every finite prefix. -/
theorem prefix_root (root : Triangle Rat) (parents : Nat → Nat)
    (ls rs : Nat → Fin 3) (data : Nat → MetricData) (n : Nat) :
    canonicalPrefix root parents ls rs data n 0=root := by
  exact prefix_stable root parents ls rs data 0 n 0 (by omega) (by omega)

/-- A processed child uses the final value of its earlier parent. -/
theorem prefix_child (root : Triangle Rat) (parents : Nat → Nat)
    (ls rs : Nat → Fin 3) (data : Nat → MetricData)
    (n i : Nat) (hi : 0<i) (hin : i≤n) (hp : parents i<i) :
    canonicalPrefix root parents ls rs data n i =
      placeChild (canonicalPrefix root parents ls rs data n (parents i))
        (ls i) (rs i) (data i) := by
  cases i with
  | zero => omega
  | succ k =>
    have hself := prefix_stable root parents ls rs data (k+1) n (k+1)
      (by omega) hin
    have hpar := prefix_stable root parents ls rs data k n (parents (k+1))
      (by omega) (by omega)
    rw [hself]
    simp only [canonicalPrefix,ite_true]
    rw [←hpar]

/-- The actual candidate recurrence, independent of any metric or
nonoverlap property. -/
theorem candidate_child (input : Input) (i : Nat) (hi : 0<i)
    (hF : i<input.length) (hp : parent input i<i) :
    candidate input i = placeChild (candidate input (parent input i))
      (left input i) (right input i) (spatialData (face input i) (area input i)) := by
  exact prefix_child _ _ _ _ _ (input.length-1) i hi (by omega) hp

/-- Every designated hinge of a valid input is glued by construction,
even if unrelated faces of the resulting candidate overlap. -/
theorem candidate_tree (input : Input) (hv : InputValid input) :
    TreeGlued input.length (parent input) (left input) (right input) (candidate input) := by
  intro i hi hF
  have hp := (hv.2.2 i hi hF).1
  rw [candidate_child input i hi hF hp]
  exact ⟨hp,rfl,rfl⟩

/-- Every face of the actual deterministic candidate has the original
physical spatial edge lengths. No acceptance premise is used. -/
theorem candidate_develops (input : Input) (hv : InputValid input)
    (i : Nat) (hi : i<input.length) :
    Develops (candidate input i) (face input i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hz : i=0
    · subst i
      rw [candidate_root]
      exact realizes_develops _ _ _ (spatialRoot_realizes _ _ (hv.2.1 0 hi).2)
    · have hip : 0<i := by omega
      obtain ⟨hp,_,ha,hb⟩ := hv.2.2 i hip hi
      have hmetric := ih (parent input i) hp (by omega)
      have hed := develops_corner_distance _ _ hmetric (left input i) (right input i)
      have hed' : sq (sub (corner (candidate input (parent input i)) (right input i))
          (corner (candidate input (parent input i)) (left input i))) =
          (spatialData (face input i) (area input i)).s := by
        rw [hed,←ha,←hb]
        rfl
      rw [candidate_child input i hip hi hp]
      exact realizes_develops _ _ _ (placeChild_realizes _ _ _ _
        (spatialData_valid _ _ (hv.2.1 i hi).2) hed')

/-- Once the input checks pass, all remaining metric and designated-hinge
checks are consequences of the deterministic computation. -/
theorem check_iff_nonoverlap (input : Input) :
    check input=true ↔ InputValid input ∧ checkLayout input.length (candidate input)=true := by
  constructor
  · intro h
    obtain ⟨hv,_,_,hd⟩ := (check_decompose input).mp h
    exact ⟨hv,hd⟩
  · rintro ⟨hv,hd⟩
    exact (check_decompose input).mpr
      ⟨hv,candidate_tree input hv,candidate_develops input hv,hd⟩

end ConvexUnfolding.TargetRuntime.CandidateGeometry
