module

public import ConvexUnfolding.Polyhedron.Source.FixedSourceBoundary

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Exact fixed/source vertex allocation, derived from the actual allocator and
the actual keyed execution. The source interval is reserved, the lower labels
are shifted, and the combined labels are precisely the full output range. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.SourceLabelAllocation
open CircuitProgram KeyedInterpreter LookupAssociation MacroStores
  FixedGuardData FixedGuardConstruction FixedAssociation

def allocationInverse (v : Nat) : Nat :=
  if v<10 then v else if v<78 then v+4 else if v=78 then 898 else
  if v=79 then 899 else if v<148 then v+2 else if v=148 then 900 else
  if v<285 then v+1 else if v<289 then v-275 else v-3

theorem allocation_inverse (v : Nat) (hv : v<901) :
    allocationInverse v<901 ∧ allocation (allocationInverse v)=v := by
  unfold allocationInverse allocation
  grind (splits := 80)

theorem fixed_label_mem (v : Nat) : v∈allVertexLabels ↔ v<901 := by
  constructor
  · exact fixed_vertex_labels_bounded v
  · intro hv
    obtain ⟨hi,he⟩ := allocation_inverse v hv
    rw [fixed_vertex_allocation]
    exact List.mem_map.mpr ⟨allocationInverse v,List.mem_range.mpr hi,he⟩

theorem shifted_label_mem (n v : Nat) :
    v∈allVertexLabels.map (sourceShift n) ↔ v<285 ∨ (285+n≤v ∧ v<901+n) := by
  constructor
  · intro hm
    obtain ⟨w,hw,he⟩ := List.mem_map.mp hm
    have hw' := (fixed_label_mem w).mp hw
    unfold sourceShift at he
    split at he <;> omega
  · intro hv
    rcases hv with htop | hlower
    · refine List.mem_map.mpr ⟨v,(fixed_label_mem v).mpr (by omega),?_⟩
      simp [sourceShift,htop]
    · refine List.mem_map.mpr ⟨v-n,(fixed_label_mem (v-n)).mpr (by omega),?_⟩
      have hlarge : ¬v-n<285 := by omega
      simp only [sourceShift,hlarge,ite_false]
      omega

def sourceLabels (n : Nat) : List Nat := (List.range n).map (fun i => 285+i)
def completeLabels (n : Nat) : List Nat := allVertexLabels.map (sourceShift n)++sourceLabels n

theorem source_label_mem (n v : Nat) : v∈sourceLabels n ↔ 285≤v ∧ v<285+n := by
  simp only [sourceLabels,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,he⟩; omega
  · intro hv
    exact ⟨v-285,by omega,by omega⟩

theorem complete_label_mem (n v : Nat) : v∈completeLabels n ↔ v<901+n := by
  simp only [completeLabels,List.mem_append,shifted_label_mem,source_label_mem]
  omega

theorem complete_label_count (n : Nat) : (completeLabels n).length=901+n := by
  simp only [completeLabels,sourceLabels,List.length_append,List.length_map,List.length_range,fixed_vertex_count]

theorem source_labels_fresh (n : Nat) : (sourceLabels n).Nodup := by
  exact (show (List.range n).Nodup from List.nodup_range).map (fun i => 285+i)
    (fun _ _ hne he => hne (by omega))

theorem complete_labels_fresh (n : Nat) : (completeLabels n).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨fixed_vertex_labels_fresh.map (sourceShift n)
    (fun _ _ hne he => hne (sourceShift_injective n he)),source_labels_fresh n,?_⟩
  intro a ha b hb he
  have hfixed := (shifted_label_mem n a).mp ha
  have hsource := (source_label_mem n b).mp hb
  omega

/-- The actual keyed fixed output has precisely the two allocated intervals;
this conclusion contains no assumed dictionary coverage property. -/
theorem fixed_points_none_iff (env : List Node) (n : Nat) (relief : Nat → Rat)
    (last : State)
    (ho : KeyedInterpreter.history (initial env n) (fixedOperations n relief)=some last) (v : Nat) :
    last.points v=none ↔ ¬(v<285 ∨ (285+n≤v ∧ v<901+n)) := by
  obtain ⟨_,computed,_,hkey,_,_,_,_,_,_,hd⟩ := fixed_keyed_association env n relief
  have he : computed=last := Option.some.inj (hkey.symm.trans ho)
  subst computed
  exact (hd v).trans (not_congr (shifted_label_mem n v))

theorem fixed_source_interval_empty (env : List Node) (n : Nat) (relief : Nat → Rat)
    (last : State)
    (ho : KeyedInterpreter.history (initial env n) (fixedOperations n relief)=some last)
    (i : Nat) (hi : i<n) : last.points (285+i)=none := by
  apply (fixed_points_none_iff env n relief last ho (285+i)).mpr
  omega

end ConvexUnfolding.SectionC.SourceLabelAllocation
