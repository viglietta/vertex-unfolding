module

public import ConvexUnfolding.Development.MaskAdapter

/-!
# Original-face geometric correctness of the executed mask adapter

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
-/

@[expose] public section

namespace ConvexUnfolding.MaskAdapter

open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity
  AffineNormalization RationalTreeDevelopment RationalDevelopmentCertificate
  SpatialDevelopmentCertificate ConnectedDevelopment CanonicalTreeUnfolding
  MaskPermutation BoundedDevelopmentCertificate

/-- The mesh check contains no unproved convexity or development condition. -/
theorem checkMesh_correct (m : Mesh) : checkMesh m=true ↔ MeshValid m := by
  simp only [checkMesh, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, checkArea_correct, MeshValid, and_assoc]

/-- Every two-sided face inverse and labeled-edge coverage condition is executed. -/
theorem checkRoute_correct (m : Mesh) (mask : List Bool) (r : List Visit) :
    checkRoute m mask r=true ↔ RouteValid m mask r := by
  simp only [checkRoute, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨hm,hr,hn,h0,hp,hc,hi,hf,hl,he⟩
    refine ⟨hm,hr,hn,h0,hp,hc,hi,hf,?_,?_⟩
    · intro i hip hil
      rcases hl i hil with hz | h
      · omega
      · exact h
    · intro e hel heb
      rcases he e hel with hz | h
      · have hfalse : true=false := heb.symm.trans hz
        cases hfalse
      · obtain ⟨i,hil,hip,hei⟩ := h
        exact ⟨i,hip,hil,hei⟩
  · rintro ⟨hm,hr,hn,h0,hp,hc,hi,hf,hl,he⟩
    refine ⟨hm,hr,hn,h0,hp,hc,hi,hf,?_,?_⟩
    · intro i hil
      by_cases hz : i=0
      · exact Or.inl hz
      · exact Or.inr (hl i (by omega) hil)
    · intro e hel
      cases heb : mask.getD e false
      · exact Or.inl rfl
      · obtain ⟨i,hip,hil,hei⟩ := he e hel heb
        exact Or.inr ⟨i,hil,hip,hei⟩

private theorem getD_default_irrel {α : Type u} (xs : List α) (i : Nat) (a b : α)
    (hi : i<xs.length) : xs.getD i a=xs.getD i b := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi)

private theorem getD_map_local {α : Type u} {β : Type v} (f : α → β)
    (xs : List α) (a : α) (i : Nat) :
    (xs.map f).getD i (f a)=f (xs.getD i a) := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih => cases i with
    | zero => rfl
    | succ i => exact ih i

@[simp] theorem records_length (m : Mesh) (r : List Visit) :
    (records m r).length=r.length := by simp [records]

/-- The record list is an actual map of the computed route, including default discipline. -/
theorem record_at (m : Mesh) (r : List Visit) (i : Nat) (hi : i<r.length) :
    DeterministicTreeChecker.record (records m r) i=orderedRecord m (visitAt r i) := by
  unfold DeterministicTreeChecker.record records visitAt
  rw [getD_default_irrel (r.map (orderedRecord m)) i
    DeterministicTreeChecker.defaultRecord (orderedRecord m rootVisit) (by simpa using hi)]
  exact getD_map_local _ _ _ _

@[simp] theorem face_record (m : Mesh) (r : List Visit) (i : Nat) (hi : i<r.length) :
    DeterministicTreeChecker.face (records m r) i=
      spatial (visitAt r i).order (faceAt m (visitAt r i).source).triangle := by
  rw [DeterministicTreeChecker.face,record_at m r i hi]; rfl

@[simp] theorem area_record (m : Mesh) (r : List Visit) (i : Nat) (hi : i<r.length) :
    DeterministicTreeChecker.area (records m r) i=(faceAt m (visitAt r i).source).area := by
  rw [DeterministicTreeChecker.area,record_at m r i hi]; rfl

@[simp] theorem parent_record (m : Mesh) (r : List Visit) (i : Nat) (hi : i<r.length) :
    DeterministicTreeChecker.parent (records m r) i=(visitAt r i).parent := by
  rw [DeterministicTreeChecker.parent,record_at m r i hi]; rfl

@[simp] theorem left_record (m : Mesh) (r : List Visit) (i : Nat) (hi : i<r.length) :
    DeterministicTreeChecker.left (records m r) i=(visitAt r i).left := by
  rw [DeterministicTreeChecker.left,record_at m r i hi]; rfl

@[simp] theorem right_record (m : Mesh) (r : List Visit) (i : Nat) (hi : i<r.length) :
    DeterministicTreeChecker.right (records m r) i=(visitAt r i).right := by
  rw [DeterministicTreeChecker.right,record_at m r i hi]; rfl

/-- The checked order is injective on face labels. -/
theorem route_source_injective (m : Mesh) (mask : List Bool) (r : List Visit)
    (h : RouteValid m mask r) (i j : Nat) (hi : i<r.length) (hj : j<r.length)
    (he : (visitAt r i).source=(visitAt r j).source) : i=j := by
  have hai := (h.2.2.2.2.2.2.1 i hi).2
  have haj := (h.2.2.2.2.2.2.1 j hj).2
  rw [he,haj] at hai
  exact hai.symm

/-- The explicitly computed inverse is injective on original face labels. -/
theorem route_inverse_injective (m : Mesh) (mask : List Bool) (r : List Visit)
    (h : RouteValid m mask r) (i j : Nat) (hi : i<m.faces.length) (hj : j<m.faces.length)
    (he : sourceToOrder r i=sourceToOrder r j) : i=j := by
  have hai := (h.2.2.2.2.2.2.2.1 i hi).2
  have haj := (h.2.2.2.2.2.2.2.1 j hj).2
  rw [he,haj] at hai
  exact hai.symm

/-- Parent and child corner transports imply the literal spatial hinge equations. -/
theorem corresponds_spatial (m : Mesh) (e : Edge) (p v : Visit)
    (he : EdgeValid m e) (hc : Corresponds e p v) :
    v.left≠v.right ∧
    (spatial v.order (faceAt m v.source).triangle).a =
      spatialCorner (spatial p.order (faceAt m p.source).triangle) v.left ∧
    (spatial v.order (faceAt m v.source).triangle).b =
      spatialCorner (spatial p.order (faceAt m p.source).triangle) v.right := by
  obtain ⟨hf0,hf1,hf,hl0,hl1,hsa,hsb⟩ := he
  rcases hc with ⟨hp,hv,hpa,hpb,hva,hvb⟩ | ⟨hp,hv,hpa,hpb,hva,hvb⟩
  · refine ⟨?_,?_,?_⟩
    · intro hz
      have : e.left0=e.right0 := hpa.symm.trans ((congrArg p.order.index hz).trans hpb)
      exact hl0 this
    · simp only [spatialCorner_spatial]
      simp only [spatial]
      rw [hva,hpa,←hv,←hp]
      exact hsa.symm
    · simp only [spatialCorner_spatial]
      simp only [spatial]
      rw [hvb,hpb,←hv,←hp]
      exact hsb.symm
  · refine ⟨?_,?_,?_⟩
    · intro hz
      have : e.left1=e.right1 := hpa.symm.trans ((congrArg p.order.index hz).trans hpb)
      exact hl1 this
    · simp only [spatialCorner_spatial]
      simp only [spatial]
      rw [hva,hpa,←hv,←hp]
      exact hsa
    · simp only [spatialCorner_spatial]
      simp only [spatial]
      rw [hvb,hpb,←hv,←hp]
      exact hsb

/-- Generated records satisfy the existing executed input predicate. -/
theorem records_valid (m : Mesh) (mask : List Bool) (r : List Visit)
    (hm : MeshValid m) (hr : RouteValid m mask r) :
    DeterministicTreeChecker.InputValid (records m r) := by
  obtain ⟨hlen,hsize,hpos,hroot,horder,hcount,hinv,hfor,hlink,hcover⟩ := hr
  refine ⟨by simpa using hpos,?_,?_⟩
  · intro i hi
    have hil : i<r.length := by simpa using hi
    have hface := hm.2.1 (visitAt r i).source (hinv i hil).1
    rw [area_record m r i hil,face_record m r i hil]
    exact ⟨hface.1,area_permute _ _ _ hface.2⟩
  · intro i hip hi
    have hil : i<r.length := by simpa using hi
    obtain ⟨hp,he,hbit,hc⟩ := hlink i hip hil
    have hpl : (visitAt r i).parent<r.length := by omega
    have hs := corresponds_spatial m (edgeAt m (visitAt r i).edge)
      (visitAt r (visitAt r i).parent) (visitAt r i) (hm.2.2 _ he) hc
    unfold DeterministicTreeChecker.LinkValid
    rw [parent_record m r i hil,left_record m r i hil,right_record m r i hil,
      face_record m r i hil,face_record m r _ hpl]
    exact ⟨hp,hs⟩

variable {K : Type u}

/-- Transport a layout to the computed traversal and incoming-edge corner order. -/
def orderedLayout (r : List Visit) (q : Nat → Triangle K) (i : Nat) : Triangle K :=
  permute (visitAt r i).order (q (visitAt r i).source)

/-- Transport a layout back to original face and corner labels by the checked inverse. -/
def originalLayout (r : List Visit) (q : Nat → Triangle K) (f : Nat) : Triangle K :=
  permute (visitAt r (sourceToOrder r f)).order.inverse (q (sourceToOrder r f))

theorem ordered_original (m : Mesh) (mask : List Bool) (r : List Visit)
    (hr : RouteValid m mask r) (q : Nat → Triangle K) (i : Nat) (hi : i<r.length) :
    orderedLayout r (originalLayout r q) i=q i := by
  have hinv := (hr.2.2.2.2.2.2.1 i hi).2
  unfold orderedLayout originalLayout
  rw [hinv]
  simpa only [inverse_inverse] using permute_inverse (visitAt r i).order.inverse (q i)

/-- Corner transport turns each labeled-edge equality into the ordered hinge equality. -/
theorem corresponds_planar (e : Edge) (p v : Visit) (hc : Corresponds e p v)
    (q : Nat → Triangle K) :
    (corner (q e.face0) e.left0=corner (q e.face1) e.left1 ∧
      corner (q e.face0) e.right0=corner (q e.face1) e.right1) ↔
    ((permute v.order (q v.source)).a=corner (permute p.order (q p.source)) v.left ∧
      (permute v.order (q v.source)).b=corner (permute p.order (q p.source)) v.right) := by
  rcases hc with ⟨hp,hv,hpa,hpb,hva,hvb⟩ | ⟨hp,hv,hpa,hpb,hva,hvb⟩
  · simp only [corner_permute]
    simp only [permute]
    rw [hva,hvb,hpa,hpb,←hv,←hp]
    exact ⟨fun h => ⟨h.1.symm,h.2.symm⟩,fun h => ⟨h.1.symm,h.2.symm⟩⟩
  · simp only [corner_permute]
    simp only [permute]
    rw [hva,hvb,hpa,hpb,←hv,←hp]

/-- All retained labeled edges are glued exactly when the derived parent hinges are. -/
theorem maskGlued_iff_tree (m : Mesh) (mask : List Bool) (r : List Visit)
    (hr : RouteValid m mask r) (q : Nat → Triangle K) :
    MaskGlued m mask q ↔
    TreeGlued (records m r).length (DeterministicTreeChecker.parent (records m r))
      (DeterministicTreeChecker.left (records m r))
      (DeterministicTreeChecker.right (records m r)) (orderedLayout r q) := by
  obtain ⟨hlen,hsize,hpos,hroot,horder,hcount,hinv,hfor,hlink,hcover⟩ := hr
  constructor
  · intro hg i hip hi
    have hil : i<r.length := by simpa using hi
    obtain ⟨hp,he,hbit,hc⟩ := hlink i hip hil
    have hpL : (visitAt r i).parent<r.length := by omega
    have hh := (corresponds_planar (edgeAt m (visitAt r i).edge)
      (visitAt r (visitAt r i).parent) (visitAt r i) hc q).mp (hg _ he hbit)
    rw [parent_record m r i hil,left_record m r i hil,right_record m r i hil]
    exact ⟨hp,hh⟩
  · intro ht e he hb
    obtain ⟨i,hip,hil,hie⟩ := hcover e he hb
    obtain ⟨hp,hei,hbit,hc⟩ := hlink i hip hil
    have hh := ht i hip (by simpa using hil)
    rw [parent_record m r i hil,left_record m r i hil,right_record m r i hil] at hh
    have hh' := (corresponds_planar (edgeAt m (visitAt r i).edge)
      (visitAt r (visitAt r i).parent) (visitAt r i) hc q).mpr hh.2
    simpa only [hie] using hh'

variable [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Exact geometric semantics is independent of both generated permutations. -/
theorem records_geometric_iff (m : Mesh) (mask : List Bool) (r : List Visit)
    (hr : RouteValid m mask r) :
    (∃q : Nat → Triangle K,
      TreeGlued (records m r).length (DeterministicTreeChecker.parent (records m r))
        (DeterministicTreeChecker.left (records m r))
        (DeterministicTreeChecker.right (records m r)) q ∧
      (∀i, i<(records m r).length → Develops (q i) (DeterministicTreeChecker.face (records m r) i)) ∧
      PairwiseDisjoint (records m r).length q) ↔ Geometric (K:=K) m mask := by
  obtain ⟨hlen,hsize,hpos,hroot,horder,hcount,hinv,hfor,hlink,hcover⟩ := hr
  have hr : RouteValid m mask r := ⟨hlen,hsize,hpos,hroot,horder,hcount,hinv,hfor,hlink,hcover⟩
  constructor
  · rintro ⟨q,ht,hm,hd⟩
    refine ⟨originalLayout r q,?_,?_,?_⟩
    · apply (maskGlued_iff_tree m mask r hr _).mpr
      intro i hip hi
      have hil : i<r.length := by simpa using hi
      obtain ⟨hp,ha,hb⟩ := ht i hip hi
      have hpL : DeterministicTreeChecker.parent (records m r) i<r.length := by
        simpa using Nat.lt_trans hp hi
      rw [ordered_original m mask r hr q i hil,
        ordered_original m mask r hr q _ hpL]
      exact ⟨hp,ha,hb⟩
    · intro f hf
      obtain ⟨hi,hs⟩ := hfor f hf
      have hh := hm (sourceToOrder r f) (by simpa using hi)
      rw [face_record m r _ hi,hs] at hh
      have hp := develops_permute (visitAt r (sourceToOrder r f)).order.inverse _ _ hh
      simpa only [originalLayout,spatial_inverse] using hp
    · intro f g hf hg hfg
      obtain ⟨hfi,hfs⟩ := hfor f hf
      obtain ⟨hgi,hgs⟩ := hfor g hg
      have hij : sourceToOrder r f≠sourceToOrder r g := by
        intro he; exact hfg (route_inverse_injective m mask r hr f g hf hg he)
      exact (disjoint_permute _ _ _ _).mpr (hd _ _ (by simpa using hfi) (by simpa using hgi) hij)
  · rintro ⟨q,hg,hm,hd⟩
    refine ⟨orderedLayout r q,(maskGlued_iff_tree m mask r hr q).mp hg,?_,?_⟩
    · intro i hi
      have hil : i<r.length := by simpa using hi
      rw [face_record m r i hil]
      exact develops_permute _ _ _ (hm _ (hinv i hil).1)
    · intro i j hi hj hij
      have hil : i<r.length := by simpa using hi
      have hjl : j<r.length := by simpa using hj
      have hsource : (visitAt r i).source≠(visitAt r j).source := by
        intro he; exact hij (route_source_injective m mask r hr i j hil hjl he)
      exact (disjoint_permute _ _ _ _).mpr (hd _ _ (hinv i hil).1 (hinv j hjl).1 hsource)

/-- Exact original-face geometric equivalence for the actual total algorithm.
The remaining structural term consists solely of executed incidence/order checks;
it is not an assumed existence or correctness field. -/
theorem check_correct (m : Mesh) (mask : List Bool) :
    check m mask=true ↔
      MeshValid m ∧ RouteValid m mask (traversal m mask) ∧ Geometric (K:=K) m mask := by
  simp only [check,Bool.and_eq_true,checkMesh_correct,checkRoute_correct]
  constructor
  · rintro ⟨⟨hm,hr⟩,hc⟩
    have hg := ((DeterministicTreeChecker.check_correct (K:=K) _).mp hc).2
    exact ⟨hm,hr,(records_geometric_iff m mask _ hr).mp hg⟩
  · rintro ⟨hm,hr,hg⟩
    refine ⟨⟨hm,hr⟩,(DeterministicTreeChecker.check_correct (K:=K) _).mpr ?_⟩
    exact ⟨records_valid m mask _ hm hr,(records_geometric_iff m mask _ hr).mpr hg⟩

/-- Rejection caused by a malformed mask or an invalid incidence table is total. -/
theorem rejected_of_invalid_mesh (m : Mesh) (mask : List Bool) (hm : ¬MeshValid m) :
    check m mask=false := by
  cases hc : check m mask
  · rfl
  · exact False.elim (hm ((check_correct (K:=Rat) m mask).mp hc).1)

theorem rejected_of_wrong_mask_length (m : Mesh) (mask : List Bool)
    (hm : mask.length≠m.edges.length) : check m mask=false := by
  cases hc : check m mask
  · rfl
  · exact False.elim (hm ((check_correct (K:=Rat) m mask).mp hc).2.1.1)

end ConvexUnfolding.MaskAdapter
