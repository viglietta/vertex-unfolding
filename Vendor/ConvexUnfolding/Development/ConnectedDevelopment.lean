module

public import ConvexUnfolding.Development.SpatialDevelopmentCertificate

/-!
# Rationality of arbitrary connected developments

Copyright (c) 2026 Robert D. Barish. Apache-2.0.

Connectivity is expressed by finite paths of actual hinge identifications.
No tree, traversal order, or distinguished incoming face edge is supplied.
The theorem propagates rationality along those paths after one physical-scale
root normalization. Quantitative word-size and machine-time bounds are separate.
-/

@[expose] public section

namespace ConvexUnfolding.ConnectedDevelopment

open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity
  AffineNormalization RationalTreeDevelopment RationalDevelopmentCertificate
  SpatialDevelopmentCertificate

attribute [local instance] Semiring.natCast Ring.intCast

/-- Cyclic relabelling of a planar triangle. -/
def rotate {K : Type u} (q : Triangle K) : Triangle K := ⟨q.b,q.c,q.a⟩

/-- The same cyclic relabelling of the spatial input triangle. -/
def rotateSpatial (q : SpatialTriangle) : SpatialTriangle := ⟨q.b,q.c,q.a⟩

/-- Cyclic relabelling preserves the actual oriented spatial area vector. -/
theorem rotate_area (q : SpatialTriangle) (d : Rat) (h : AreaCertificate q d) :
    AreaCertificate (rotateSpatial q) d := by
  refine ⟨h.1,?_⟩
  have he : RationalArea.cross3 (sideU (rotateSpatial q)) (sideV (rotateSpatial q)) =
      RationalArea.cross3 (sideU q) (sideV q) := by
    cases q
    simp only [sideU,sideV,rotateSpatial,RationalArea.sub3,RationalArea.cross3]
    congr 1 <;> grind
  rw [he]
  exact h.2

variable {K : Type u} [Field K]
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- Reversing a planar difference preserves its squared length. -/
theorem squared_distance_symm (p q : Point K) : sq (sub p q)=sq (sub q p) := by
  unfold sq sub dot
  grind

theorem spatial_squared_distance_symm (p q : RationalArea.Q3) :
    RationalArea.sq3 (RationalArea.sub3 p q)=RationalArea.sq3 (RationalArea.sub3 q p) := by
  unfold RationalArea.sq3 RationalArea.sub3 RationalArea.dot3
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- Cyclic relabelling preserves the three physical side-length equations. -/
theorem rotate_develops (q : Triangle K) (s : SpatialTriangle) (h : Develops q s) :
    Develops (rotate q) (rotateSpatial s) := by
  obtain ⟨hab,hac,hbc⟩ := h
  have hsp : RationalArea.sub3 (sideU s) (sideV s)=RationalArea.sub3 s.b s.c := by
    cases s
    simp only [sideU,sideV,RationalArea.sub3]
    congr 1 <;> grind
  have hsp' : RationalArea.sub3 (sideU (rotateSpatial s)) (sideV (rotateSpatial s))=
      RationalArea.sub3 s.c s.a := by
    cases s
    simp only [sideU,sideV,rotateSpatial,RationalArea.sub3]
    congr 1 <;> grind
  unfold Develops
  simp only [rotate,rotateSpatial,sideU,sideV]
  refine ⟨?_,?_,?_⟩
  · rw [squared_distance_symm,hbc,hsp,spatial_squared_distance_symm]
  · rw [squared_distance_symm,hab,spatial_squared_distance_symm]
    rfl
  · rw [hac]
    congr 2
    cases s
    simp only [sideV,RationalArea.sub3]
    congr 1 <;> grind

/-- An actual planar point is represented by exact rational coordinates. -/
def RationalPoint (p : Point K) : Prop := ∃r : Point Rat, p=liftPoint r

/-- All three corners have rational representatives. -/
def RationalFace (q : Triangle K) : Prop := ∃r : Triangle Rat, q=liftTriangle r

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem rational_face_corners (q : Triangle K) (h : RationalFace q) :
    RationalPoint q.a ∧ RationalPoint q.b ∧ RationalPoint q.c := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨⟨r.a,rfl⟩,⟨r.b,rfl⟩,⟨r.c,rfl⟩⟩

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem rational_corners_face (q : Triangle K)
    (ha : RationalPoint q.a) (hb : RationalPoint q.b) (hc : RationalPoint q.c) :
    RationalFace q := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  refine ⟨⟨a,b,c⟩,?_⟩
  cases q
  simp_all [liftTriangle]

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem rational_corner (q : Triangle K) (i : Fin 3) (h : RationalFace q) :
    RationalPoint (corner q i) := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨corner r i,corner_lift r i⟩

/-- Rational endpoints of a spatial rational-area triangle force its third
developed corner to be rational, at the original physical scale. -/
theorem third_rational (q : Triangle K) (s : SpatialTriangle) (d : Rat)
    (ha : RationalPoint q.a) (hb : RationalPoint q.b)
    (harea : AreaCertificate s d) (hm : Develops q s) : RationalPoint q.c := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have hr : Realizes ⟨liftPoint a,liftPoint b,q.c⟩ (spatialData s d) := by
    have h := develops_realizes q s d hm
    unfold Realizes at h ⊢
    simpa only [ha,hb] using h
  exact third_corner_rational a b q.c (spatialData s d) (spatialData_valid s d harea) hr

/-- Any two distinct stored corners suffice; no face ordering is imposed. -/
theorem two_corners_rational (q : Triangle K) (s : SpatialTriangle) (d : Rat)
    (i j : Fin 3) (hij : i≠j)
    (hi : RationalPoint (corner q i)) (hj : RationalPoint (corner q j))
    (harea : AreaCertificate s d) (hm : Develops q s) : RationalFace q := by
  have hcases (k : Fin 3) : k=0 ∨ k=1 ∨ k=2 := by omega
  have hbc (hb : RationalPoint q.b) (hc : RationalPoint q.c) : RationalFace q := by
    have ha := third_rational (rotate q) (rotateSpatial s) d hb hc
      (rotate_area s d harea) (rotate_develops q s hm)
    exact rational_corners_face q ha hb hc
  have hca (hc : RationalPoint q.c) (ha : RationalPoint q.a) : RationalFace q := by
    have hb := third_rational (rotate (rotate q)) (rotateSpatial (rotateSpatial s)) d hc ha
      (rotate_area _ d (rotate_area s d harea))
      (rotate_develops _ _ (rotate_develops q s hm))
    exact rational_corners_face q ha hb hc
  rcases hcases i with rfl | rfl | rfl <;>
    rcases hcases j with rfl | rfl | rfl <;>
    simp only [corner] at hi hj <;>
    first
    | exact False.elim (hij rfl)
    | exact rational_corners_face q hi hj (third_rational q s d hi hj harea hm)
    | exact rational_corners_face q hj hi (third_rational q s d hj hi harea hm)
    | exact hbc hi hj
    | exact hbc hj hi
    | exact hca hi hj
    | exact hca hj hi

/-- Select the same stored corner in the spatial triangle. -/
def spatialCorner (q : SpatialTriangle) (i : Fin 3) : RationalArea.Q3 :=
  if i.val=0 then q.a else if i.val=1 then q.b else q.c

/-- A finite face-to-face hinge shares two spatial corners and identifies
their two planar images. Distinct local indices specify a full edge. -/
def Hinged (F : Nat) (faces : Nat → SpatialTriangle) (q : Nat → Triangle K)
    (i j : Nat) : Prop :=
  i<F ∧ j<F ∧ ∃a b c d : Fin 3, a≠b ∧ c≠d ∧
    spatialCorner (faces i) a=spatialCorner (faces j) c ∧
    spatialCorner (faces i) b=spatialCorner (faces j) d ∧
    corner (q i) a=corner (q j) c ∧ corner (q i) b=corner (q j) d

/-- Finite reachability, without a supplied tree or numbering. -/
inductive Reach (R : Nat → Nat → Prop) (start : Nat) : Nat → Prop where
  | refl : Reach R start start
  | step {i j} : Reach R start i → R i j → Reach R start j

/-- Every finite face is connected to the root through actual hinges. -/
def Connected (F : Nat) (faces : Nat → SpatialTriangle) (q : Nat → Triangle K) : Prop :=
  ∀i, i<F → Reach (Hinged F faces q) 0 i

/-- A true hinge propagates rationality from the known face to its neighbor. -/
theorem hinge_rational (F : Nat) (faces : Nat → SpatialTriangle) (q : Nat → Triangle K)
    (delta : Nat → Rat) (i j : Nat) (hh : Hinged F faces q i j)
    (hi : RationalFace (q i)) (harea : AreaCertificate (faces j) (delta j))
    (hm : Develops (q j) (faces j)) : RationalFace (q j) := by
  obtain ⟨_,_,a,b,c,d,hab,hcd,_,_,he1,he2⟩ := hh
  have hc : RationalPoint (corner (q j) c) := by rw [←he1]; exact rational_corner _ a hi
  have hd : RationalPoint (corner (q j) d) := by rw [←he2]; exact rational_corner _ b hi
  exact two_corners_rational _ _ _ c d hcd hc hd harea hm

/-- Rationality propagates along arbitrary finite hinge paths. -/
theorem connected_rational_faces (F : Nat) (faces : Nat → SpatialTriangle)
    (q : Nat → Triangle K) (delta : Nat → Rat) (hroot : RationalFace (q 0))
    (hc : Connected F faces q)
    (harea : ∀i, i<F → AreaCertificate (faces i) (delta i))
    (hm : ∀i, i<F → Develops (q i) (faces i)) :
    ∀i, i<F → RationalFace (q i) := by
  intro i hi
  have hr := hc i hi
  induction hr with
  | refl => exact hroot
  | @step i j hpath hstep ih =>
      exact hinge_rational F faces q delta i j hstep (ih hstep.1)
        (harea j hstep.2.1) (hm j hstep.2.1)

/-- Finite reachability is preserved when each actual edge is preserved. -/
theorem reach_map (R T : Nat → Nat → Prop) (h : ∀i j, R i j → T i j)
    (start goal : Nat) (hr : Reach R start goal) : Reach T start goal := by
  induction hr with
  | refl => exact .refl
  | step hp he ih => exact .step ih (h _ _ he)

omit [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- Applying one point map preserves all exact hinge identifications. -/
theorem hinged_map (F : Nat) (faces : Nat → SpatialTriangle) (q : Nat → Triangle K)
    (f : Point K → Point K) (i j : Nat) (h : Hinged F faces q i j) :
    Hinged F faces (fun i => mapTriangle f (q i)) i j := by
  obtain ⟨hi,hj,a,b,c,d,hab,hcd,hs1,hs2,he1,he2⟩ := h
  refine ⟨hi,hj,a,b,c,d,hab,hcd,hs1,hs2,?_,?_⟩
  · rw [corner_map,corner_map,he1]
  · rw [corner_map,corner_map,he2]

omit [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- Global point maps preserve the complete connected-hinge predicate. -/
theorem connected_map (F : Nat) (faces : Nat → SpatialTriangle) (q : Nat → Triangle K)
    (f : Point K → Point K) (h : Connected F faces q) :
    Connected F faces (fun i => mapTriangle f (q i)) := by
  intro i hi
  exact reach_map _ _ (hinged_map F faces q f) 0 i (h i hi)

/-- The rational representatives preserve every actual hinge, not only a
selected spanning tree. The input spatial edges are unchanged. -/
theorem hinged_reflect (F : Nat) (faces : Nat → SpatialTriangle) (q : Nat → Triangle K)
    (r : Nat → Triangle Rat) (hr : ∀i, i<F → q i=liftTriangle (r i))
    (i j : Nat) (h : Hinged F faces q i j) : Hinged F faces r i j := by
  obtain ⟨hi,hj,a,b,c,d,hab,hcd,hs1,hs2,he1,he2⟩ := h
  rw [hr i hi,hr j hj,corner_lift,corner_lift] at he1 he2
  exact ⟨hi,hj,a,b,c,d,hab,hcd,hs1,hs2,
    liftPoint_injective _ _ he1,liftPoint_injective _ _ he2⟩

/-- Canonical rational representatives preserve actual hinge connectivity. -/
theorem connected_reflect (F : Nat) (faces : Nat → SpatialTriangle)
    (q : Nat → Triangle K) (r : Nat → Triangle Rat)
    (hr : ∀i, i<F → q i=liftTriangle (r i)) (hc : Connected F faces q) :
    Connected F faces r := by
  intro i hi
  exact reach_map _ _ (hinged_reflect F faces q r hr) 0 i (hc i hi)

/-- Rational metric equations hold iff their canonical field images hold. -/
theorem develops_lift (q : Triangle Rat) (s : SpatialTriangle) :
    Develops (liftTriangle (K:=K) q) s ↔ Develops q s := by
  simp only [Develops,liftTriangle,←lift_sub,lift_sq,embed_eq_iff,embed_self]

/-- The one global root isometry preserves every physical face metric. -/
theorem develops_normalize (s t q : Triangle K) (face : SpatialTriangle)
    (hd : orient s.a s.b s.c≠0) (hg : RootGram s t) (hm : Develops q face) :
    Develops (mapTriangle (normalize s t) q) face := by
  obtain ⟨h1,h2,h3⟩ := hm
  exact ⟨(normalize_squared_distance s t hd hg q.b q.a).trans h1,
    (normalize_squared_distance s t hd hg q.c q.a).trans h2,
    (normalize_squared_distance s t hd hg q.b q.c).trans h3⟩

/-- Every connected, nonoverlapping development of rational spatial triangles
with nonzero rational areas has an exact rational certificate. This statement
uses actual shared spatial edges, ordinary metric preservation, and finite
hinge-path connectivity; it assumes no supplied tree or face ordering. -/
theorem connected_development_certificate (F : Nat) (hF : 0<F)
    (faces : Nat → SpatialTriangle) (delta : Nat → Rat) (q : Nat → Triangle K)
    (harea : ∀i, i<F → AreaCertificate (faces i) (delta i))
    (hmetric : ∀i, i<F → Develops (q i) (faces i))
    (hconn : Connected F faces q) (hdisjoint : PairwiseDisjoint F q) :
    ∃r : Nat → Triangle Rat, r 0=spatialRoot (faces 0) (delta 0) ∧
      Connected F faces r ∧ (∀i, i<F → Develops (r i) (faces i)) ∧
      checkLayout F r=true ∧
      (∀i, i<F → mapTriangle
        (normalize (q 0) (liftTriangle (spatialRoot (faces 0) (delta 0)))) (q i)=
        liftTriangle (r i)) := by
  classical
  let root := spatialRoot (faces 0) (delta 0)
  have hv0 := spatialData_valid (faces 0) (delta 0) (harea 0 hF)
  have hm0 := develops_realizes (q 0) (faces 0) (delta 0) (hmetric 0 hF)
  have hd := metric_nondegenerate (q 0) (spatialData (faces 0) (delta 0))
    hv0 (harea 0 hF).1 hm0
  have hrootmetric := (realizes_lift (K:=K) root (spatialData (faces 0) (delta 0))).mpr
    (spatialRoot_realizes (faces 0) (delta 0) (harea 0 hF))
  have hg := realizes_rootGram (q 0) (liftTriangle (K:=K) root)
    (spatialData (faces 0) (delta 0)) hm0 hrootmetric
  let f := normalize (q 0) (liftTriangle (K:=K) root)
  let q' := fun i => mapTriangle f (q i)
  have hroot : q' 0=liftTriangle root := normalize_root _ _ hd hg
  have hc' : Connected F faces q' := connected_map F faces q f hconn
  have hm' : ∀i, i<F → Develops (q' i) (faces i) :=
    fun i hi => develops_normalize _ _ _ _ hd hg (hmetric i hi)
  have hrat := connected_rational_faces F faces q' delta ⟨root,hroot⟩ hc' harea hm'
  let r := fun i => if hi : i<F then Classical.choose (hrat i hi) else root
  have hr : ∀i, i<F → q' i=liftTriangle (r i) := by
    intro i hi
    dsimp [r]
    rw [dite_eq_left hi]
    exact Classical.choose_spec (hrat i hi)
  have hmrat : ∀i, i<F → Develops (r i) (faces i) := by
    intro i hi
    apply (develops_lift (K:=K) (r i) (faces i)).mp
    rw [←hr i hi]
    exact hm' i hi
  refine ⟨r,?_,connected_reflect F faces q' r hr hc',hmrat,?_,hr⟩
  · apply liftTriangle_injective (K:=K)
    exact (hr 0 hF).symm.trans hroot
  · apply (checkLayout_correct F r).mpr
    constructor
    · intro i hi
      exact metric_nondegenerate (r i) (spatialData (faces i) (delta i))
        (spatialData_valid _ _ (harea i hi)) (harea i hi).1
        (develops_realizes _ _ _ (hmrat i hi))
    · intro i j hi hj hij
      apply disjoint_reflect (K:=K)
      rw [←hr i hi,←hr j hj]
      exact (normalize_disjoint _ _ _ _ hd hg).mpr (hdisjoint i j hi hj hij)

end ConvexUnfolding.ConnectedDevelopment
