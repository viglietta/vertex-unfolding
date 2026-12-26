module

public import ConvexUnfolding.Development.CanonicalTreeUnfolding
public import ConvexUnfolding.Development.AreaHeight

/-!
# Deterministic checking of an actual spatial retained tree

Copyright (c) 2026 Robert D. Barish. Apache-2.0.

The input is a finite list of rational spatial face records, including a
parent-before-child retained tree. Areas, spatial hinges, planar gluing,
physical metrics, and nonoverlap are checked, not assumed. The checker guesses
no coordinates, paths, signs, denominators, or traversal. This does not yet
parse a convex polyhedron or extract this order from its genuine-edge mask.
-/

@[expose] public section

namespace ConvexUnfolding.DeterministicTreeChecker

open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity
  AffineNormalization RationalTreeDevelopment RationalDevelopmentCertificate
  SpatialDevelopmentCertificate ConnectedDevelopment FieldExtensionCertificate
  BoundedDevelopmentCertificate CanonicalTreeUnfolding
  SpatialInputBounds RationalHeight EncodedAttachment

/-- One finite spatial record. The root's parent fields are unused. -/
structure FaceRecord where
  triangle : SpatialTriangle
  area : Rat
  parent : Nat
  left : Fin 3
  right : Fin 3

/-- Out-of-range default; all meaningful scans are explicitly length-bounded. -/
def defaultRecord : FaceRecord :=
  ⟨⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,0,0,0,1⟩

abbrev Input := List FaceRecord

def record (input : Input) (i : Nat) : FaceRecord := input.getD i defaultRecord
def face (input : Input) (i : Nat) : SpatialTriangle := (record input i).triangle
def area (input : Input) (i : Nat) : Rat := (record input i).area
def parent (input : Input) (i : Nat) : Nat := (record input i).parent
def left (input : Input) (i : Nat) : Fin 3 := (record input i).left
def right (input : Input) (i : Nat) : Fin 3 := (record input i).right

/-- A designated parent edge is an actual shared spatial edge. -/
def LinkValid (input : Input) (i : Nat) : Prop :=
  parent input i < i ∧ left input i ≠ right input i ∧
  (face input i).a = spatialCorner (face input (parent input i)) (left input i) ∧
  (face input i).b = spatialCorner (face input (parent input i)) (right input i)

instance (input : Input) (i : Nat) : Decidable (LinkValid input i) := by
  unfold LinkValid
  infer_instance

/-- Literal nonemptiness, positive exact areas, and valid designated hinges. -/
def InputValid (input : Input) : Prop :=
  0 < input.length ∧
  (∀ i, i < input.length → 0 < area input i ∧ AreaCertificate (face input i) (area input i)) ∧
  (∀ i, 0 < i → i < input.length → LinkValid input i)

def checkInput (input : Input) : Bool :=
  decide (0 < input.length) &&
  (List.range input.length).all (fun i =>
    decide (0 < area input i) && checkArea (face input i) (area input i)) &&
  (List.range input.length).all (fun i => decide (i = 0) || decide (LinkValid input i))

theorem checkInput_correct (input : Input) :
    checkInput input = true ↔ InputValid input := by
  simp only [checkInput, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq, checkArea_correct, InputValid]
  constructor
  · rintro ⟨⟨hn,ha⟩,hl⟩
    refine ⟨hn,ha,?_⟩
    intro i hi hF
    rcases hl i hF with hz | hv
    · omega
    · exact hv
  · rintro ⟨hn,ha,hl⟩
    refine ⟨⟨hn,ha⟩,?_⟩
    intro i hF
    by_cases hi : i=0
    · exact Or.inl hi
    · exact Or.inr (hl i (by omega) hF)

/-- The one candidate uses the physical-scale rational root and computed sides. -/
def candidate (input : Input) : Nat → Triangle Rat :=
  canonicalLayout input.length (spatialRoot (face input 0) (area input 0))
    (parent input) (left input) (right input)
    (fun i => spatialData (face input i) (area input i))

/-- Finite checking of the designated planar hinge equalities. -/
def checkTree (input : Input) (q : Nat → Triangle Rat) : Bool :=
  (List.range input.length).all fun i => decide (i=0) ||
    (decide (parent input i<i) &&
      decide ((q i).a=corner (q (parent input i)) (left input i)) &&
      decide ((q i).b=corner (q (parent input i)) (right input i)))

theorem checkTree_correct (input : Input) (q : Nat → Triangle Rat) :
    checkTree input q=true ↔
      TreeGlued input.length (parent input) (left input) (right input) q := by
  simp only [checkTree, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, TreeGlued]
  constructor
  · intro h i hi hF
    rcases h i hF with hz | ⟨⟨hp,ha⟩,hb⟩
    · omega
    · exact ⟨hp,ha,hb⟩
  · intro h i hF
    by_cases hi : i=0
    · exact Or.inl hi
    · obtain ⟨hp,ha,hb⟩ := h i (by omega) hF
      exact Or.inr ⟨⟨hp,ha⟩,hb⟩

/-- Total deterministic geometric acceptance. Invalid records return false. -/
def check (input : Input) : Bool :=
  let q := candidate input
  checkInput input && checkTree input q &&
    (List.range input.length).all (fun i => checkMetrics (q i) (face input i)) &&
    checkLayout input.length q

theorem check_decompose (input : Input) :
    check input=true ↔ InputValid input ∧
      TreeGlued input.length (parent input) (left input) (right input) (candidate input) ∧
      (∀ i, i<input.length → Develops (candidate input i) (face input i)) ∧
      checkLayout input.length (candidate input)=true := by
  simp only [check, Bool.and_eq_true, checkInput_correct, checkTree_correct,
    List.all_eq_true, List.mem_range, checkMetrics_correct]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨a,b,c,d⟩,
    fun ⟨a,b,c,d⟩ => ⟨⟨⟨a,b⟩,c⟩,d⟩⟩

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Computed spatial Gram equations imply the ordinary physical metric equations. -/
theorem realizes_develops (q : Triangle K) (s : SpatialTriangle) (d : Rat)
    (h : Realizes q (spatialData s d)) : Develops q s := by
  obtain ⟨hs,hp,ht⟩ := h
  refine ⟨hs,ht,?_⟩
  rw [triangle_third_sq,hs,ht,hp]
  rw [RationalArea.sq3_sub,embed_sub,embed_add,embed_mul]
  have htwo : embed (K:=K) (2 : Rat)=(2 : K) :=
    (Field.NormNum.ofNat_eq (α:=K) 2).symm
  rw [htwo]
  rfl

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- The literal designated hinges remain glued in any ordered field. -/
theorem tree_lift (input : Input) (q : Nat → Triangle Rat)
    (h : TreeGlued input.length (parent input) (left input) (right input) q) :
    TreeGlued input.length (parent input) (left input) (right input)
      (fun i => liftTriangle (K:=K) (q i)) := by
  intro i hi hF
  obtain ⟨hp,ha,hb⟩ := h i hi hF
  refine ⟨hp,?_,?_⟩
  · change liftPoint (q i).a = corner (liftTriangle (q (parent input i))) (left input i)
    rw [corner_lift,ha]
  · change liftPoint (q i).b = corner (liftTriangle (q (parent input i))) (right input i)
    rw [corner_lift,hb]

omit [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- Accepted designated hinges imply actual finite hinge-path connectivity. -/
theorem tree_connected (input : Input) (hv : InputValid input)
    (q : Nat → Triangle K)
    (ht : TreeGlued input.length (parent input) (left input) (right input) q) :
    Connected input.length (face input) q := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hz : i=0
    · subst i
      exact .refl
    · have hip : 0<i := by omega
      obtain ⟨hp,ha,hb⟩ := ht i hip hi
      obtain ⟨_,he,hsa,hsb⟩ := hv.2.2 i hip hi
      have hpar : parent input i<input.length := by omega
      apply Reach.step (ih (parent input i) hp hpar)
      refine ⟨hpar,hi,left input i,right input i,0,1,he,by decide,?_,?_,?_,?_⟩
      · exact hsa.symm
      · exact hsb.symm
      · exact ha.symm
      · exact hb.symm

/-- Exact geometric correctness, with no unproved correctness fields and no
coordinate or traversal certificates among the checker's inputs. -/
theorem check_correct (input : Input) :
    check input=true ↔ InputValid input ∧
      ∃ q : Nat → Triangle K,
        TreeGlued input.length (parent input) (left input) (right input) q ∧
        (∀ i, i<input.length → Develops (q i) (face input i)) ∧
        PairwiseDisjoint input.length q := by
  constructor
  · intro h
    obtain ⟨hv,ht,hm,hl⟩ := (check_decompose input).mp h
    refine ⟨hv,fun i => liftTriangle (candidate input i),tree_lift input _ ht,?_,?_⟩
    · intro i hi
      exact (develops_lift (K:=K) _ _).mpr (hm i hi)
    · exact ((rational_layout_certificate (K:=K) input.length _).mp hl).2
  · rintro ⟨hv,q,ht,hm,hd⟩
    have harea := fun i hi => (hv.2.1 i hi).2
    have hedge := fun i hi hF => (hv.2.2 i hi hF).2.1
    obtain ⟨r,hr0,hrt,hrm,hrcheck,_⟩ := spatial_development_certificate
      input.length hv.1 (parent input) (left input) (right input)
      (face input) (area input) q harea hm ht hd
    have hrd := ((checkLayout_correct input.length r).mp hrcheck).2
    have hcan : ∀ i, i<input.length → candidate input i=r i :=
      canonicalLayout_complete input.length _ (parent input) (left input) (right input)
        (fun i => spatialData (face input i) (area input i)) r hr0 hrt hedge
        (fun i hi => spatialData_valid _ _ (harea i hi))
        (fun i hi => (harea i hi).1) hrm hrd
    apply (check_decompose input).mpr
    refine ⟨hv,?_,?_,?_⟩
    · intro i hi hF
      obtain ⟨hp,ha,hb⟩ := hrt i hi hF
      rw [hcan i hF,hcan (parent input i) (by omega)]
      exact ⟨hp,ha,hb⟩
    · intro i hi
      rw [hcan i hi]
      exact realizes_develops _ _ _ (hrm i hi)
    · apply (checkLayout_correct input.length _).mpr
      refine ⟨?_,?_⟩
      · intro i hi
        rw [hcan i hi]
        exact ((checkLayout_correct input.length r).mp hrcheck).1 i hi
      · intro i j hi hj hij
        rw [hcan i hi,hcan j hj]
        exact hrd i j hi hj hij

/-- Soundness includes actual retained-hinge connectivity. -/
theorem check_sound (input : Input) (h : check input=true) :
    InputValid input ∧
    Connected input.length (face input) (fun i => liftTriangle (K:=K) (candidate input i)) ∧
    (∀ i, i<input.length → Develops (liftTriangle (K:=K) (candidate input i)) (face input i)) ∧
    PairwiseDisjoint input.length (fun i => liftTriangle (K:=K) (candidate input i)) := by
  obtain ⟨hv,ht,hm,hl⟩ := (check_decompose input).mp h
  exact ⟨hv,tree_connected input hv _ (tree_lift input _ ht),
    fun i hi => (develops_lift (K:=K) _ _).mpr (hm i hi),
    ((rational_layout_certificate (K:=K) input.length _).mp hl).2⟩

/-- Malformed semantic records cannot be accepted. -/
theorem invalid_rejected (input : Input) (h : ¬InputValid input) : check input=false := by
  cases he : check input
  · rfl
  · exact False.elim (h ((check_decompose input).mp he).1)

theorem empty_rejected : check []=false := by decide +kernel

/-- The actual recursive constructor preserves its physical-scale root. -/
theorem candidate_root (input : Input) :
    candidate input 0=spatialRoot (face input 0) (area input 0) := by
  have h : ∀ n, canonicalPrefix (spatialRoot (face input 0) (area input 0))
      (parent input) (left input) (right input)
      (fun i => spatialData (face input i) (area input i)) n 0 =
        spatialRoot (face input 0) (area input 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [canonicalPrefix, Nat.zero_ne_add_one, ite_false, ih]
  exact h (input.length-1)

/-- Every accepted deterministic coordinate has the baseline explicit bit bound.
The area bound is derived from the supplied spatial coordinates themselves. -/
theorem accepted_candidate_coordinate_bound (input : Input) (B : Nat)
    (hcheck : check input=true)
    (hs : ∀ i, i<input.length → SpatialHeight B (face input i))
    (i : Nat) (hi : i<input.length) :
    ∃ out : RationalArea.RationalTriangle, decodeTriangle out=candidate input i ∧
      out.Bounded (2^(AreaHeight.coordinateOnlyExponent input.length B)) := by
  obtain ⟨hv,ht,hm,_⟩ := (check_decompose input).mp hcheck
  exact connected_input_encoding input.length hv.1 (24*B+16)
    (face input) (area input) (candidate input)
    (fun j hj => AreaHeight.spatial_height_enlarge (hs j hj))
    (fun j hj => AreaHeight.area_height (hs j hj) (hv.2.1 j hj).2)
    (fun j hj => (hv.2.1 j hj).2) hm (tree_connected input hv _ ht)
    (candidate_root input) i hi

/-- A nonplanar two-face hinge, checked at its original physical metric. -/
def bentExample : Input :=
  [⟨⟨⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩⟩,1,0,0,1⟩,
   ⟨⟨⟨0,0,0⟩,⟨1,0,0⟩,⟨0,0,1⟩⟩,1,0,0,1⟩]

theorem bent_example_accepted : check bentExample=true := by decide +kernel

def axisPoint (i : Nat) : RationalArea.Q3 :=
  if i%4=0 then ⟨1,0,0⟩ else if i%4=1 then ⟨0,1,0⟩
  else if i%4=2 then ⟨-1,0,0⟩ else ⟨0,-1,0⟩

/-- Five quarter-turn faces: the first and fifth have the same planar interior. -/
def overlappingFan : Input := (List.range 5).map fun i =>
  ⟨⟨⟨0,0,0⟩,axisPoint i,axisPoint (i+1)⟩,1,i-1,0,2⟩

theorem overlapping_fan_valid : checkInput overlappingFan=true := by decide +kernel

theorem overlapping_fan_rejected : check overlappingFan=false := by decide +kernel

/-- A false positive area declaration is rejected by actual arithmetic. -/
theorem false_area_rejected :
    check [⟨⟨⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩⟩,2,0,0,1⟩]=false := by
  decide +kernel

/-- Congruent edges at different spatial locations do not define a hinge. -/
theorem false_spatial_hinge_rejected :
    check [⟨⟨⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩⟩,1,0,0,1⟩,
      ⟨⟨⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,1⟩⟩,1,0,0,1⟩]=false := by
  decide +kernel

end ConvexUnfolding.DeterministicTreeChecker
