module

public import ConvexUnfolding.Development.MaskTopology

/-!
# Invariants of the actual deterministic mask traversal

Copyright (c) 2026 Robert D. Barish. Apache-2.0.
-/

@[expose] public section
namespace ConvexUnfolding.MaskAdapter

/-- Each scan preserves the already-discovered prefix. -/
theorem scanEdge_extends (m : Mesh) (mask : List Bool) (parent : Nat)
    (r : List Visit) (ei : Nat) :
    ∃ tail, scanEdge m mask parent r ei = r ++ tail := by
  unfold scanEdge
  split
  · exact ⟨[], by simp⟩
  · dsimp only
    split
    · exact ⟨[], by simp⟩
    · split
      · exact ⟨[], by simp⟩
      · exact ⟨_, rfl⟩

/-- Source labels are never inserted twice. -/
theorem scanEdge_sources_nodup (m : Mesh) (mask : List Bool) (parent : Nat)
    (r : List Visit) (ei : Nat) (hr : (r.map Visit.source).Nodup) :
    ((scanEdge m mask parent r ei).map Visit.source).Nodup := by
  unfold scanEdge
  split
  · exact hr
  · dsimp only
    split
    · exact hr
    · split
      · exact hr
      · rename_i hnew
        simp only [List.any_eq_true, beq_iff_eq] at hnew
        simp_all [List.nodup_append]

/-- Source bounds are preserved by each scan of a valid actual edge. -/
theorem scanEdge_sources_bounded (m : Mesh) (mask : List Bool) (parent : Nat)
    (r : List Visit) (ei : Nat)
    (hr : ∀ v ∈ r, v.source < m.faces.length)
    (he : EdgeValid m (edgeAt m ei)) :
    ∀ v ∈ scanEdge m mask parent r ei, v.source < m.faces.length := by
  intro v hv
  unfold scanEdge at hv
  split at hv
  · exact hr v hv
  · dsimp only at hv
    split at hv
    · exact hr v hv
    · rename_i f pa pb ca cb hnext
      have hf : f < m.faces.length := by
        split at hnext
        · simp only [Option.some.injEq, Prod.mk.injEq] at hnext
          rw [← hnext.1]
          exact he.2.1
        · split at hnext
          · simp only [Option.some.injEq, Prod.mk.injEq] at hnext
            rw [← hnext.1]
            exact he.1
          · simp at hnext
      split at hv
      · exact hr v hv
      · simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact hr v hv
        · exact hf

/-- Folding scans also preserves the initial list as a prefix. -/
theorem scanList_extends (m : Mesh) (mask : List Bool) (parent : Nat)
    (es : List Nat) (r : List Visit) :
    ∃ tail, es.foldl (fun s e => scanEdge m mask parent s e) r = r ++ tail := by
  induction es generalizing r with
  | nil => exact ⟨[], by simp⟩
  | cons e es ih =>
      obtain ⟨a, ha⟩ := scanEdge_extends m mask parent r e
      obtain ⟨b, hb⟩ := ih (scanEdge m mask parent r e)
      exact ⟨a ++ b, by rw [List.foldl_cons, hb, ha, List.append_assoc]⟩

theorem scanList_sources_nodup (m : Mesh) (mask : List Bool) (parent : Nat)
    (es : List Nat) (r : List Visit) (hr : (r.map Visit.source).Nodup) :
    ((es.foldl (fun s e => scanEdge m mask parent s e) r).map Visit.source).Nodup := by
  induction es generalizing r with
  | nil => exact hr
  | cons e es ih => exact ih _ (scanEdge_sources_nodup m mask parent r e hr)

theorem scanList_sources_bounded (m : Mesh) (mask : List Bool) (parent : Nat)
    (es : List Nat) (r : List Visit)
    (hr : ∀ v ∈ r, v.source < m.faces.length)
    (he : ∀ e ∈ es, EdgeValid m (edgeAt m e)) :
    ∀ v ∈ es.foldl (fun s e => scanEdge m mask parent s e) r, v.source < m.faces.length := by
  induction es generalizing r with
  | nil => exact hr
  | cons e es ih =>
      exact ih _ (scanEdge_sources_bounded m mask parent r e hr (he e (by simp)))
        (fun e he' => he e (by simp [he']))

theorem scanParent_extends (m : Mesh) (mask : List Bool) (parent : Nat)
    (r : List Visit) : ∃ tail, scanParent m mask parent r = r ++ tail := by
  unfold scanParent
  split
  · exact scanList_extends m mask parent _ r
  · exact ⟨[], by simp⟩

theorem scanParent_sources_nodup (m : Mesh) (mask : List Bool) (parent : Nat)
    (r : List Visit) (hr : (r.map Visit.source).Nodup) :
    ((scanParent m mask parent r).map Visit.source).Nodup := by
  unfold scanParent
  split
  · exact scanList_sources_nodup m mask parent _ r hr
  · exact hr

theorem scanParent_sources_bounded (m : Mesh) (mask : List Bool) (parent : Nat)
    (r : List Visit) (hr : ∀ v ∈ r, v.source < m.faces.length)
    (he : ∀ e, e < m.edges.length → EdgeValid m (edgeAt m e)) :
    ∀ v ∈ scanParent m mask parent r, v.source < m.faces.length := by
  unfold scanParent
  split
  · exact scanList_sources_bounded m mask parent _ r hr
      (fun e he' => he e (List.mem_range.mp he'))
  · exact hr

theorem bfsSteps_extends (m : Mesh) (mask : List Bool) (fuel i : Nat)
    (r : List Visit) : ∃ tail, bfsSteps m mask fuel i r = r ++ tail := by
  induction fuel generalizing i r with
  | zero => exact ⟨[], by simp [bfsSteps]⟩
  | succ fuel ih =>
      obtain ⟨a, ha⟩ := scanParent_extends m mask i r
      obtain ⟨b, hb⟩ := ih (i+1) (scanParent m mask i r)
      exact ⟨a ++ b, by rw [bfsSteps, hb, ha, List.append_assoc]⟩

theorem bfsSteps_sources_nodup (m : Mesh) (mask : List Bool) (fuel i : Nat)
    (r : List Visit) (hr : (r.map Visit.source).Nodup) :
    ((bfsSteps m mask fuel i r).map Visit.source).Nodup := by
  induction fuel generalizing i r with
  | zero => exact hr
  | succ fuel ih => exact ih _ _ (scanParent_sources_nodup m mask i r hr)

theorem bfsSteps_sources_bounded (m : Mesh) (mask : List Bool) (fuel i : Nat)
    (r : List Visit) (hr : ∀ v ∈ r, v.source < m.faces.length)
    (he : ∀ e, e < m.edges.length → EdgeValid m (edgeAt m e)) :
    ∀ v ∈ bfsSteps m mask fuel i r, v.source < m.faces.length := by
  induction fuel generalizing i r with
  | zero => exact hr
  | succ fuel ih => exact ih _ _ (scanParent_sources_bounded m mask i r hr he)

/-- The concrete traversal has no repeated original face label. -/
theorem traversal_sources_nodup (m : Mesh) (mask : List Bool) :
    ((traversal m mask).map Visit.source).Nodup := by
  unfold traversal
  split
  · simp
  · exact bfsSteps_sources_nodup m mask _ _ _ (by simp)

/-- Every discovered face is a valid original face on an input-valid mesh. -/
theorem traversal_sources_bounded (m : Mesh) (mask : List Bool) (hm : MeshValid m) :
    ∀ v ∈ traversal m mask, v.source < m.faces.length := by
  unfold traversal
  split
  · simp
  · exact bfsSteps_sources_bounded m mask _ _ _ (by simp [rootVisit, hm.1]) hm.2.2

/-- The queue never has more visits than the mesh has faces. -/
theorem traversal_length_le (m : Mesh) (mask : List Bool) (hm : MeshValid m) :
    (traversal m mask).length ≤ m.faces.length := by
  have hn := traversal_sources_nodup m mask
  have hb := traversal_sources_bounded m mask hm
  have hs : (traversal m mask).map Visit.source ⊆ List.range m.faces.length := by
    intro f hf
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
    exact List.mem_range.mpr (hb v hv)
  simpa using hn.length_le_of_subset hs

/-- Existing visit records, including their corner orders, are unchanged by append. -/
theorem visitAt_append (r tail : List Visit) (i : Nat) (hi : i < r.length) :
    visitAt (r ++ tail) i = visitAt r i := by
  simp only [visitAt, List.getD, List.getElem?_append_left hi]

/-- A scanned retained incidence inserts or already contains the opposite face. -/
theorem scanEdge_neighbor_present (m : Mesh) (mask : List Bool) (parent : Nat)
    (r : List Visit) (ei f : Nat) (he : EdgeValid m (edgeAt m ei))
    (hb : mask.getD ei false = true)
    (hn : ((edgeAt m ei).face0 = (visitAt r parent).source ∧ (edgeAt m ei).face1 = f) ∨
          ((edgeAt m ei).face1 = (visitAt r parent).source ∧ (edgeAt m ei).face0 = f)) :
    f ∈ (scanEdge m mask parent r ei).map Visit.source := by
  rcases hn with ⟨h0,h1⟩ | ⟨h1,h0⟩
  · simp only [scanEdge, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h0, h1]
    split
    · rename_i hmem
      obtain ⟨v,hv,hs⟩ := List.any_eq_true.mp hmem
      exact List.mem_map.mpr ⟨v,hv,by simpa using hs⟩
    · simp
  · have hne : (edgeAt m ei).face0 ≠ (visitAt r parent).source := by
      rw [← h1]
      exact he.2.2.1
    simp only [scanEdge, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hne, h1]
    rw [h0]
    split
    · rename_i hmem
      obtain ⟨v,hv,hs⟩ := List.any_eq_true.mp hmem
      exact List.mem_map.mpr ⟨v,hv,by simpa using hs⟩
    · simp

/-- Once its edge is scanned, every neighbor remains in the completed scan list. -/
theorem scanList_neighbor_present (m : Mesh) (mask : List Bool) (parent : Nat)
    (es : List Nat) (r : List Visit) (ei f : Nat) (hp : parent < r.length)
    (hei : ei ∈ es) (he : EdgeValid m (edgeAt m ei))
    (hb : mask.getD ei false = true)
    (hn : ((edgeAt m ei).face0 = (visitAt r parent).source ∧ (edgeAt m ei).face1 = f) ∨
          ((edgeAt m ei).face1 = (visitAt r parent).source ∧ (edgeAt m ei).face0 = f)) :
    f ∈ (es.foldl (fun s e => scanEdge m mask parent s e) r).map Visit.source := by
  induction es generalizing r with
  | nil => simp at hei
  | cons e es ih =>
      rcases List.mem_cons.mp hei with heq | hei
      · subst e
        have hm := scanEdge_neighbor_present m mask parent r ei f he hb hn
        obtain ⟨tail,ht⟩ := scanList_extends m mask parent es (scanEdge m mask parent r ei)
        simp only [List.foldl_cons, ht, List.map_append, List.mem_append]
        exact Or.inl hm
      · obtain ⟨tail,ht⟩ := scanEdge_extends m mask parent r e
        have hp' : parent < (scanEdge m mask parent r e).length := by simp [ht]; omega
        have hv : visitAt (scanEdge m mask parent r e) parent = visitAt r parent := by
          rw [ht]
          exact visitAt_append r tail parent hp
        exact ih _ hp' hei (by simpa [hv] using hn)

/-- A completed parent scan contains every actual retained graph neighbor. -/
theorem scanParent_neighbor_present (m : Mesh) (mask : List Bool) (parent : Nat)
    (r : List Visit) (f : Nat) (hp : parent < r.length) (hm : MeshValid m)
    (hn : Adjacent m mask (visitAt r parent).source f) :
    f ∈ (scanParent m mask parent r).map Visit.source := by
  obtain ⟨ei,hei,hb,hn⟩ := hn
  simp only [scanParent, hp, ↓reduceIte]
  exact scanList_neighbor_present m mask parent _ r ei f hp (List.mem_range.mpr hei)
    (hm.2.2 ei hei) hb hn

/-- Every visit strictly before the next queue index has had all its neighbors
inserted. This concerns actual retained graph adjacency. -/
def Processed (m : Mesh) (mask : List Bool) (r : List Visit) (next : Nat) : Prop :=
  ∀ i, i < next → i < r.length → ∀ f,
    Adjacent m mask (visitAt r i).source f → f ∈ r.map Visit.source

/-- Scanning index `next` preserves completed neighbor checks and completes
that index whenever it exists. -/
theorem scanParent_processed (m : Mesh) (mask : List Bool) (r : List Visit)
    (next : Nat) (hm : MeshValid m) (hr : Processed m mask r next) :
    Processed m mask (scanParent m mask next r) (next+1) := by
  intro i hi hir f hf
  obtain ⟨tail, ht⟩ := scanParent_extends m mask next r
  have hio : i < r.length := by
    by_cases hn : next < r.length
    · omega
    · simpa [scanParent, hn] using hir
  have hv : visitAt (scanParent m mask next r) i = visitAt r i := by
    rw [ht]
    exact visitAt_append r tail i hio
  rw [hv] at hf
  by_cases hil : i < next
  · have hmem := hr i hil hio f hf
    rw [ht, List.map_append, List.mem_append]
    exact Or.inl hmem
  · have heq : i = next := by omega
    subst i
    exact scanParent_neighbor_present m mask next r f hio hm hf

/-- Every completed BFS iteration executes the next parent's full scan. -/
theorem bfsSteps_processed (m : Mesh) (mask : List Bool) (fuel next : Nat)
    (r : List Visit) (hm : MeshValid m) (hr : Processed m mask r next) :
    Processed m mask (bfsSteps m mask fuel next r) (next+fuel) := by
  induction fuel generalizing next r with
  | zero => simpa [bfsSteps] using hr
  | succ fuel ih =>
      have hh := ih (next+1) (scanParent m mask next r) (scanParent_processed m mask r next hm hr)
      simpa [bfsSteps, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

/-- On a nonempty mesh, the actual traversal is exactly the stated finite BFS. -/
theorem traversal_eq_bfsSteps (m : Mesh) (mask : List Bool) (hm : MeshValid m) :
    traversal m mask = bfsSteps m mask m.faces.length 0 [rootVisit] := by
  have hn : m.faces.isEmpty = false := by
    cases h : m.faces with
    | nil => have hp := hm.1; simp [h] at hp
    | cons a xs => simp [h]
  simp [traversal, hn]

/-- All actual queue entries have been fully scanned after the fixed face-count
number of steps. This theorem does not assume graph connectivity. -/
theorem traversal_processed (m : Mesh) (mask : List Bool) (hm : MeshValid m) :
    Processed m mask (traversal m mask) m.faces.length := by
  rw [traversal_eq_bfsSteps m mask hm]
  simpa using bfsSteps_processed m mask m.faces.length 0 [rootVisit] hm (by intro i hi; omega)

/-- Every actual retained neighbor of a discovered face is discovered. -/
theorem traversal_closed (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (f g : Nat) (hf : f ∈ (traversal m mask).map Visit.source)
    (hfg : Adjacent m mask f g) :
    g ∈ (traversal m mask).map Visit.source := by
  obtain ⟨v,hv,heq⟩ := List.mem_map.mp hf
  obtain ⟨i,hi,hvi⟩ := List.mem_iff_getElem.mp hv
  have hsource : (visitAt (traversal m mask) i).source = f := by
    simp only [visitAt, List.getD, List.getElem?_eq_getElem hi, Option.getD_some, hvi]
    exact heq
  have hil : i < m.faces.length := Nat.lt_of_lt_of_le hi (traversal_length_le m mask hm)
  apply traversal_processed m mask hm i hil hi g
  simpa [hsource] using hfg

/-- Root face zero is always present on an input-valid mesh. -/
theorem traversal_root_present (m : Mesh) (mask : List Bool) (hm : MeshValid m) :
    0 ∈ (traversal m mask).map Visit.source := by
  rw [traversal_eq_bfsSteps m mask hm]
  obtain ⟨tail,ht⟩ := bfsSteps_extends m mask m.faces.length 0 [rootVisit]
  rw [ht]
  simp [rootVisit]

/-- Every graph-reachable face is found by the actual fixed-fuel traversal. -/
theorem traversal_reachable_present (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (f : Nat) (hf : ConnectedDevelopment.Reach (Adjacent m mask) 0 f) :
    f ∈ (traversal m mask).map Visit.source := by
  induction hf with
  | refl => exact traversal_root_present m mask hm
  | step hr he ih => exact traversal_closed m mask hm _ _ ih he

/-- Actual graph connectivity implies that every original face is visited. -/
theorem traversal_all_faces (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (hc : MaskConnected m mask) :
    ∀ f, f < m.faces.length → f ∈ (traversal m mask).map Visit.source := by
  intro f hf
  exact traversal_reachable_present m mask hm f (hc f hf)

/-- On a connected valid mesh, the computed route has exactly one visit per
original face. No route correctness hypothesis appears here. -/
theorem traversal_length_eq (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (hc : MaskConnected m mask) : (traversal m mask).length = m.faces.length := by
  have hle := traversal_length_le m mask hm
  have hs : List.range m.faces.length ⊆ (traversal m mask).map Visit.source := by
    intro f hf
    exact traversal_all_faces m mask hm hc f (List.mem_range.mp hf)
  have hge := List.nodup_range.length_le_of_subset hs
  simp only [List.length_range, List.length_map] at hge
  omega

@[simp] theorem visitAt_eq_getElem (r : List Visit) (i : Nat) (hi : i < r.length) :
    visitAt r i = r[i] := by
  simp only [visitAt, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Distinct positions of a source-unique queue have distinct original labels. -/
theorem source_index_injective (r : List Visit) (hr : (r.map Visit.source).Nodup)
    (i j : Nat) (hi : i < r.length) (hj : j < r.length)
    (he : (visitAt r i).source = (visitAt r j).source) : i = j := by
  have hi' : i < (r.map Visit.source).length := by simpa using hi
  have hj' : j < (r.map Visit.source).length := by simpa using hj
  apply (List.getElem_inj (i:=i) (j:=j) (h₀:=hi') (h₁:=hj') hr).mp
  simpa only [List.getElem_map, visitAt_eq_getElem r i hi, visitAt_eq_getElem r j hj] using he

/-- `findIdx` recovers every position of the actual source-unique queue. -/
theorem sourceToOrder_visitAt (r : List Visit) (hr : (r.map Visit.source).Nodup)
    (i : Nat) (hi : i < r.length) : sourceToOrder r (visitAt r i).source = i := by
  unfold sourceToOrder
  apply (List.findIdx_eq hi).mpr
  constructor
  · simp [visitAt_eq_getElem r i hi]
  · intro j hji
    have hj : j < r.length := Nat.lt_trans hji hi
    have hne : r[j].source ≠ (visitAt r i).source := by
      intro he
      have he' : (visitAt r j).source = (visitAt r i).source := by
        simpa only [visitAt_eq_getElem r j hj] using he
      have hji' := source_index_injective r hr j i hj hi he'
      omega
    simp [hne]

/-- Every present label has a valid `findIdx` index and decodes back to itself. -/
theorem sourceToOrder_present (r : List Visit) (f : Nat) (hf : f ∈ r.map Visit.source) :
    sourceToOrder r f < r.length ∧ (visitAt r (sourceToOrder r f)).source = f := by
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hf
  have hi : sourceToOrder r f < r.length := by
    apply List.findIdx_lt_length.mpr
    exact ⟨v,hv,by simp [he]⟩
  refine ⟨hi,?_⟩
  have hp := List.findIdx_getElem (p:=fun v : Visit => v.source == f) (xs:=r) (w:=hi)
  rw [visitAt_eq_getElem r _ hi]
  exact (beq_iff_eq).mp hp

/-- The computed route has exactly the prescribed root record. -/
theorem traversal_root (m : Mesh) (mask : List Bool) (hm : MeshValid m) :
    visitAt (traversal m mask) 0 = rootVisit := by
  rw [traversal_eq_bfsSteps m mask hm]
  obtain ⟨tail,ht⟩ := bfsSteps_extends m mask m.faces.length 0 [rootVisit]
  rw [ht, visitAt_append [rootVisit] tail 0 (by simp)]
  rfl

/-- The first inverse permutation check is a theorem of the computed BFS. -/
theorem traversal_backward_inverse (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (i : Nat) (hi : i < (traversal m mask).length) :
    (visitAt (traversal m mask) i).source < m.faces.length ∧
      sourceToOrder (traversal m mask) (visitAt (traversal m mask) i).source = i := by
  refine ⟨?_, sourceToOrder_visitAt _ (traversal_sources_nodup m mask) i hi⟩
  apply traversal_sources_bounded m mask hm
  rw [visitAt_eq_getElem _ i hi]
  exact List.getElem_mem hi

/-- The second inverse permutation check follows from actual graph connectivity. -/
theorem traversal_forward_inverse (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (hc : MaskConnected m mask) (f : Nat) (hf : f < m.faces.length) :
    sourceToOrder (traversal m mask) f < (traversal m mask).length ∧
      (visitAt (traversal m mask) (sourceToOrder (traversal m mask) f)).source = f :=
  sourceToOrder_present _ f (traversal_all_faces m mask hm hc f hf)

end ConvexUnfolding.MaskAdapter
