module

public import ConvexUnfolding.Development.MaskPermutation

/-!
# Deterministic extraction of an ordered checker input from one labeled mask

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

The input contains actual spatial face records and an indexed incidence table.
All area, incidence, permutation, tree-order and edge-coverage conditions are
executed checks. The route is computed by breadth-first traversal; it is not a
witness. Convex-hull completeness and machine-time bounds are separate bridges.
-/

@[expose] public section

namespace ConvexUnfolding.MaskAdapter

open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity
  AffineNormalization RationalTreeDevelopment RationalDevelopmentCertificate
  SpatialDevelopmentCertificate ConnectedDevelopment CanonicalTreeUnfolding
  MaskPermutation

structure Face where
  triangle : SpatialTriangle
  area : Rat

structure Edge where
  face0 : Nat
  face1 : Nat
  left0 : Fin 3
  right0 : Fin 3
  left1 : Fin 3
  right1 : Fin 3
  deriving DecidableEq, Repr

structure Mesh where
  faces : List Face
  edges : List Edge

def defaultFace : Face := ⟨DeterministicTreeChecker.defaultRecord.triangle,0⟩
def defaultEdge : Edge := ⟨0,0,0,1,0,1⟩
def faceAt (m : Mesh) (i : Nat) : Face := m.faces.getD i defaultFace
def edgeAt (m : Mesh) (e : Nat) : Edge := m.edges.getD e defaultEdge

/-- Incidence validity is checked on actual rational spatial endpoints. -/
def EdgeValid (m : Mesh) (e : Edge) : Prop :=
  e.face0<m.faces.length ∧ e.face1<m.faces.length ∧ e.face0≠e.face1 ∧
  e.left0≠e.right0 ∧ e.left1≠e.right1 ∧
  spatialCorner (faceAt m e.face0).triangle e.left0 =
    spatialCorner (faceAt m e.face1).triangle e.left1 ∧
  spatialCorner (faceAt m e.face0).triangle e.right0 =
    spatialCorner (faceAt m e.face1).triangle e.right1

instance (m : Mesh) (e : Edge) : Decidable (EdgeValid m e) := by
  unfold EdgeValid; infer_instance

def MeshValid (m : Mesh) : Prop :=
  0<m.faces.length ∧
  (∀i, i<m.faces.length → 0<(faceAt m i).area ∧
    AreaCertificate (faceAt m i).triangle (faceAt m i).area) ∧
  (∀e, e<m.edges.length → EdgeValid m (edgeAt m e))

def checkMesh (m : Mesh) : Bool :=
  decide (0<m.faces.length) &&
  (List.range m.faces.length).all (fun i =>
    decide (0<(faceAt m i).area) && BoundedDevelopmentCertificate.checkArea (faceAt m i).triangle (faceAt m i).area) &&
  (List.range m.edges.length).all (fun e => decide (EdgeValid m (edgeAt m e)))

/-- Generated traversal data. No field is supplied by the mask witness. -/
structure Visit where
  source : Nat
  order : Order
  parent : Nat
  left : Fin 3
  right : Fin 3
  edge : Nat
  deriving DecidableEq, Repr

def rootVisit : Visit := ⟨0,.abc,0,0,1,0⟩
def visitAt (r : List Visit) (i : Nat) : Visit := r.getD i rootVisit
def sourceToOrder (r : List Visit) (f : Nat) : Nat := r.findIdx (fun v => v.source==f)

def orderedRecord (m : Mesh) (v : Visit) : DeterministicTreeChecker.FaceRecord :=
  ⟨spatial v.order (faceAt m v.source).triangle, (faceAt m v.source).area,
    v.parent,v.left,v.right⟩
def records (m : Mesh) (r : List Visit) : DeterministicTreeChecker.Input := r.map (orderedRecord m)

/-- Scan a labeled edge once. Appending never changes an existing visit. -/
def scanEdge (m : Mesh) (mask : List Bool) (parent : Nat)
    (r : List Visit) (ei : Nat) : List Visit :=
  if !(mask.getD ei false) then r else
  let p := visitAt r parent
  let e := edgeAt m ei
  let next : Option (Nat × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
    if e.face0=p.source then some (e.face1,e.left0,e.right0,e.left1,e.right1)
    else if e.face1=p.source then some (e.face0,e.left1,e.right1,e.left0,e.right0)
    else none
  match next with
  | none => r
  | some (f,pa,pb,ca,cb) =>
    if r.any (fun v => v.source==f) then r
    else r ++ [⟨f,fromPair ca cb,parent,p.order.inverse.index pa,
      p.order.inverse.index pb,ei⟩]

def scanParent (m : Mesh) (mask : List Bool) (i : Nat) (r : List Visit) : List Visit :=
  if i<r.length then
    (List.range m.edges.length).foldl (fun s e => scanEdge m mask i s e) r
  else r

def bfsSteps (m : Mesh) (mask : List Bool) : Nat → Nat → List Visit → List Visit
  | 0, _, r => r
  | fuel+1, i, r => bfsSteps m mask fuel (i+1) (scanParent m mask i r)

/-- Root face zero; parents and neighbor edges are processed in increasing order. -/
def traversal (m : Mesh) (mask : List Bool) : List Visit :=
  if m.faces.isEmpty then [] else bfsSteps m mask m.faces.length 0 [rootVisit]

/-- The local corner transport refers to the actual labeled incidence entry. -/
def Corresponds (e : Edge) (p v : Visit) : Prop :=
  (e.face0=p.source ∧ e.face1=v.source ∧
    p.order.index v.left=e.left0 ∧ p.order.index v.right=e.right0 ∧
    v.order.first=e.left1 ∧ v.order.second=e.right1) ∨
  (e.face1=p.source ∧ e.face0=v.source ∧
    p.order.index v.left=e.left1 ∧ p.order.index v.right=e.right1 ∧
    v.order.first=e.left0 ∧ v.order.second=e.right0)

instance (e : Edge) (p v : Visit) : Decidable (Corresponds e p v) := by
  unfold Corresponds; infer_instance

def LinkMatches (m : Mesh) (mask : List Bool) (r : List Visit) (i : Nat) : Prop :=
  let v := visitAt r i
  v.parent<i ∧ v.edge<m.edges.length ∧ mask.getD v.edge false=true ∧
  Corresponds (edgeAt m v.edge) (visitAt r v.parent) v

instance (m : Mesh) (mask : List Bool) (r : List Visit) (i : Nat) :
    Decidable (LinkMatches m mask r i) := by
  unfold LinkMatches; infer_instance

/-- Explicit two-sided inverse and edge-coverage invariants of a generated order.
These are finite combinatorial conditions, not geometric existence hypotheses. -/
def RouteValid (m : Mesh) (mask : List Bool) (r : List Visit) : Prop :=
  mask.length=m.edges.length ∧ r.length=m.faces.length ∧ 0<r.length ∧
  (visitAt r 0).source=0 ∧ (visitAt r 0).order=.abc ∧
  mask.count true + 1 = m.faces.length ∧
  (∀i, i<r.length → (visitAt r i).source<m.faces.length ∧
    sourceToOrder r (visitAt r i).source=i) ∧
  (∀f, f<m.faces.length → sourceToOrder r f<r.length ∧
    (visitAt r (sourceToOrder r f)).source=f) ∧
  (∀i, 0<i → i<r.length → LinkMatches m mask r i) ∧
  (∀e, e<m.edges.length → mask.getD e false=true →
    ∃i, 0<i ∧ i<r.length ∧ (visitAt r i).edge=e)

def checkRoute (m : Mesh) (mask : List Bool) (r : List Visit) : Bool :=
  decide (mask.length=m.edges.length) &&
  decide (r.length=m.faces.length) && decide (0<r.length) &&
  decide ((visitAt r 0).source=0) && decide ((visitAt r 0).order=.abc) &&
  decide (mask.count true+1=m.faces.length) &&
  (List.range r.length).all (fun i =>
    decide ((visitAt r i).source<m.faces.length ∧
      sourceToOrder r (visitAt r i).source=i)) &&
  (List.range m.faces.length).all (fun f =>
    decide (sourceToOrder r f<r.length ∧
      (visitAt r (sourceToOrder r f)).source=f)) &&
  (List.range r.length).all (fun i => decide (i=0) || decide (LinkMatches m mask r i)) &&
  (List.range m.edges.length).all (fun e => !(mask.getD e false) ||
    (List.range r.length).any (fun i => decide (0<i ∧ (visitAt r i).edge=e)))

/-- One total algorithm: all traversal data are derived from the sole mask. -/
def check (m : Mesh) (mask : List Bool) : Bool :=
  let r := traversal m mask
  checkMesh m && checkRoute m mask r && DeterministicTreeChecker.check (records m r)

/-- Original-face-order hinge equalities, referring to every retained labeled edge. -/
def MaskGlued {K : Type u} (m : Mesh) (mask : List Bool) (q : Nat → Triangle K) : Prop :=
  ∀ei, ei<m.edges.length → mask.getD ei false=true →
    let e := edgeAt m ei
    corner (q e.face0) e.left0 = corner (q e.face1) e.left1 ∧
    corner (q e.face0) e.right0 = corner (q e.face1) e.right1

/-- The ordinary geometric existence semantics in the original face numbering. -/
def Geometric {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] (m : Mesh) (mask : List Bool) : Prop :=
  ∃q : Nat → Triangle K, MaskGlued m mask q ∧
    (∀f, f<m.faces.length → Develops (q f) (faceAt m f).triangle) ∧
    PairwiseDisjoint m.faces.length q

end ConvexUnfolding.MaskAdapter
