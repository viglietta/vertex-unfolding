module

public import ConvexUnfolding.Input.BinaryTargetParser
public import ConvexUnfolding.Development.MaskAdapterCorrectness
public import ConvexUnfolding.Input.SupportingFaces

/-!
# Literal rational hull scans and the binary-to-mesh boundary

Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
No hull/facet/edge incidence is a trusted input field. Everything is derived
from the parsed vertices and sorted facet triples. The finite support checks
below have the baseline's independent exposed-face semantics. Completeness
for every real maximal facet remains a separately identified theorem.
-/

@[expose] public section

namespace ConvexUnfolding.BinaryTarget

open RationalArea SpatialDevelopmentCertificate

structure FacetLabel where
  a : Nat
  b : Nat
  c : Nat
deriving DecidableEq, Repr

abbrev EdgeLabel := Nat × Nat

def FaceCode.label (f : FaceCode) : FacetLabel := ⟨f.a,f.b,f.c⟩
def VertexCode.point (v : VertexCode) : Q3 := ⟨v.x.value,v.y.value,v.z.value⟩
def points (d : Data) : List Q3 := d.vertices.map VertexCode.point
def pointAt (vs : List Q3) (i : Nat) : Q3 := vs.getD i ⟨0,0,0⟩
def faceLabels (d : Data) : List FacetLabel := d.faces.map FaceCode.label

def candidates (n : Nat) : List FacetLabel :=
  (List.range n).flatMap fun a =>
    (List.range n).flatMap fun b =>
      ((List.range n).filter fun c => decide (a<b ∧ b<c)).map (fun c => ⟨a,b,c⟩)

theorem mem_candidates (n : Nat) (f : FacetLabel) :
    f∈candidates n ↔ f.a<f.b ∧ f.b<f.c ∧ f.c<n := by
  rcases f with ⟨a,b,c⟩
  simp only [candidates,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    decide_eq_true_eq,FacetLabel.mk.injEq]
  constructor
  · rintro ⟨x,hx,y,hy,z,⟨hz,hxy,hyz⟩,rfl,rfl,rfl⟩
    exact ⟨hxy,hyz,hz⟩
  · rintro ⟨hab,hbc,hcn⟩
    exact ⟨a,by omega,b,by omega,c,⟨hcn,hab,hbc⟩,rfl,rfl,rfl⟩

def normal (vs : List Q3) (f : FacetLabel) : Q3 :=
  cross3 (sub3 (pointAt vs f.b) (pointAt vs f.a))
    (sub3 (pointAt vs f.c) (pointAt vs f.a))

def signs (vs : List Q3) (f : FacetLabel) : List Rat :=
  vs.map fun p => dot3 (normal vs f) (sub3 p (pointAt vs f.a))

def supporting (vs : List Q3) (f : FacetLabel) : Bool :=
  decide (sq3 (normal vs f)≠0) &&
    ((signs vs f).all (fun s => decide (0≤s)) ||
     (signs vs f).all (fun s => decide (s≤0)))

def exactlyThreeZeros (vs : List Q3) (f : FacetLabel) : Bool :=
  decide (((signs vs f).filter (fun s => decide (s=0))).length=3)

def fullDimension (vs : List Q3) : Bool :=
  let origin := pointAt vs 0
  let u := sub3 (pointAt vs 1) origin
  match (vs.drop 2).find? (fun p => decide (sq3 (cross3 u (sub3 p origin))≠0)) with
  | none => false
  | some v => vs.any fun p => decide (dot3 (cross3 u (sub3 v origin)) (sub3 p origin)≠0)

def containsVertex (f : FacetLabel) (i : Nat) : Bool := decide (i=f.a ∨ i=f.b ∨ i=f.c)

/-- The same complete supporting-triple universe as the Python target.
Every supporting plane with more than three listed zero points rejects.
All listed points must occur in the resulting facet list. -/
def hullFacets (vs : List Q3) : Option (List FacetLabel) :=
  if decide (4≤vs.length ∧ vs.Nodup) && fullDimension vs then
    let fs := (candidates vs.length).filter (supporting vs)
    if fs.all (exactlyThreeZeros vs) &&
       (List.range vs.length).all (fun i => fs.any (fun f => containsVertex f i))
    then some fs else none
  else none

def supportPoint (p : Q3) : SupportingFaces.Point3 Rat := ⟨p.x,p.y,p.z⟩
def supportVertices (vs : List Q3) : List (SupportingFaces.Point3 Rat) := vs.map supportPoint

def strictSupport (vs : List Q3) (f : FacetLabel) : Bool :=
  let a := supportPoint (pointAt vs f.a)
  let b := supportPoint (pointAt vs f.b)
  let c := supportPoint (pointAt vs f.c)
  let n := supportPoint (normal vs f)
  let nn := supportPoint (scale3 (-1) (normal vs f))
  SupportingFaces.checkRationalSupport (supportVertices vs) a b c n (SupportingFaces.dot n a) ||
    SupportingFaces.checkRationalSupport (supportVertices vs) a b c nn (SupportingFaces.dot nn a)

/-- A redundant check directly exposing the supporting-plane certificate.
`BinaryHullSupport.hullFacets_all_supports` proves it follows from the actual
zero-count hull scan; it does not shrink the accepted universe. -/
def checkAllSupports (vs : List Q3) (fs : List FacetLabel) : Bool := fs.all (strictSupport vs)

def edgeOccurrences (fs : List FacetLabel) : List EdgeLabel :=
  fs.flatMap fun f => [(f.a,f.b),(f.a,f.c),(f.b,f.c)]

def unique {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a::as => if a∈as then unique as else a::unique as

theorem unique_length {α : Type} [DecidableEq α] (as : List α) :
    (unique as).length≤as.length := by
  induction as with
  | nil => simp [unique]
  | cons a as ih =>
      by_cases h : a∈as <;> simp [unique,h] <;> omega

theorem mem_unique {α : Type} [DecidableEq α] (a : α) (as : List α) :
    a∈unique as ↔ a∈as := by
  induction as with
  | nil => simp [unique]
  | cons b bs ih =>
      by_cases h : b∈bs
      · simp only [unique,h,ite_true,ih,List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (rfl | ha)
          · exact h
          · exact ha
      · simp [unique,h,ih]

def edgeLE (e f : EdgeLabel) : Bool := decide (e.1<f.1 ∨ (e.1=f.1 ∧ e.2≤f.2))
def edgeLabels (fs : List FacetLabel) : List EdgeLabel := (unique (edgeOccurrences fs)).mergeSort edgeLE

theorem edgeOccurrences_length (fs : List FacetLabel) :
    (edgeOccurrences fs).length=3*fs.length := by
  induction fs with
  | nil => simp [edgeOccurrences]
  | cons f fs ih =>
      simp only [edgeOccurrences,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil]
      change 3+(edgeOccurrences fs).length=3*(fs.length+1)
      rw [ih]
      omega

theorem edgeLabels_bound (fs : List FacetLabel) : (edgeLabels fs).length≤3*fs.length := by
  simpa [edgeLabels,edgeOccurrences_length] using unique_length (edgeOccurrences fs)

def incident (fs : List FacetLabel) (e : EdgeLabel) : List Nat :=
  (List.range fs.length).filter fun i =>
    let f := fs.getD i ⟨0,0,0⟩
    containsVertex f e.1 && containsVertex f e.2

def localCorner (f : FacetLabel) (v : Nat) : Fin 3 :=
  if v=f.a then 0 else if v=f.b then 1 else 2

def makeEdge (fs : List FacetLabel) (e : EdgeLabel) : Option MaskAdapter.Edge :=
  match incident fs e with
  | [i,j] =>
      let f := fs.getD i ⟨0,0,0⟩
      let g := fs.getD j ⟨0,0,0⟩
      some ⟨i,j,localCorner f e.1,localCorner f e.2,localCorner g e.1,localCorner g e.2⟩
  | _ => none

def mapPartial {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a::as => do
      let b ← f a
      let bs ← mapPartial f as
      some (b::bs)

theorem mapPartial_length {α β : Type} (f : α → Option β) (as : List α) (bs : List β)
    (h : mapPartial f as=some bs) : bs.length=as.length := by
  induction as generalizing bs with
  | nil =>
      simp only [mapPartial,Option.some.injEq] at h
      cases h
      rfl
  | cons a as ih =>
      unfold mapPartial at h
      obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rest,hr,h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [ih rest hr]

def spatialFace (vs : List Q3) (f : FaceCode) : MaskAdapter.Face :=
  ⟨⟨pointAt vs f.a,pointAt vs f.b,pointAt vs f.c⟩,f.area.value⟩

def meshFromData (d : Data) : Option MaskAdapter.Mesh := do
  let vs := points d
  let fs ← hullFacets vs
  if fs=faceLabels d ∧ checkAllSupports vs fs=true then do
    let es ← mapPartial (makeEdge fs) (edgeLabels fs)
    let m : MaskAdapter.Mesh := ⟨d.faces.map (spatialFace vs),es⟩
    if MaskAdapter.checkMesh m then some m else none
  else none

def parseMesh (bits : Word) : Option MaskAdapter.Mesh := do
  let d ← parse bits
  meshFromData d

theorem meshFromData_bounds (d : Data) (m : MaskAdapter.Mesh)
    (h : meshFromData d=some m) :
    m.faces.length=d.faces.length ∧ m.edges.length≤3*d.faces.length := by
  unfold meshFromData at h
  obtain ⟨fs,hfs,h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp at h
  split at h
  next hs =>
    obtain ⟨es,hes,h⟩ := Option.bind_eq_some_iff.mp h
    try dsimp at h
    split at h
    next =>
      cases Option.some.inj h
      have hl := mapPartial_length (makeEdge fs) (edgeLabels fs) es hes
      have hb := edgeLabels_bound fs
      simp only [List.length_map]
      constructor
      · trivial
      · rw [hl]
        simpa [hs.1,faceLabels] using hb
    next => simp at h
  next => simp at h

theorem parseMesh_edge_bound (bits : Word) (m : MaskAdapter.Mesh)
    (h : parseMesh bits=some m) : m.edges.length≤3*bits.length := by
  unfold parseMesh at h
  obtain ⟨d,hd,hm⟩ := Option.bind_eq_some_iff.mp h
  have hb := (meshFromData_bounds d m hm).2
  have hf := parse_face_bound bits d hd
  omega

theorem meshFromData_valid (d : Data) (m : MaskAdapter.Mesh)
    (h : meshFromData d=some m) : MaskAdapter.MeshValid m := by
  unfold meshFromData at h
  obtain ⟨fs,hfs,h⟩ := Option.bind_eq_some_iff.mp h
  try dsimp at h
  split at h
  next =>
    obtain ⟨es,hes,h⟩ := Option.bind_eq_some_iff.mp h
    try dsimp at h
    split at h
    next hc =>
      cases Option.some.inj h
      exact (MaskAdapter.checkMesh_correct _).mp hc
    next => simp at h
  next => simp at h

theorem parseMesh_valid (bits : Word) (m : MaskAdapter.Mesh)
    (h : parseMesh bits=some m) : MaskAdapter.MeshValid m := by
  unfold parseMesh at h
  obtain ⟨d,hd,hm⟩ := Option.bind_eq_some_iff.mp h
  exact meshFromData_valid d m hm

end ConvexUnfolding.BinaryTarget
