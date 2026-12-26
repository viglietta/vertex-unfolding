module

public import ConvexUnfolding.Polyhedron.Generator.GuardPlanCertified

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
The fixed history uses every published vertex label exactly once: fourteen
macro vertices followed by 887 fresh births. This concerns vertex identities;
it does not assert geometric noncoincidence for arbitrary relief values. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.FixedGuardData
open HistoryPlan

def macroVertices : List Nat := [0,1,2,3,4,5,6,7,8,9,285,286,287,288]
def allVertexLabels : List Nat := macroVertices++plan.map (fun r => r.address.vertex)

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem fixed_vertex_count : allVertexLabels.length=901 := by
  simp only [allVertexLabels,List.length_append,List.length_map,plan_birth_count]
  rfl

/-- The reference allocator reserves the three baseline labels and the four
lower macro labels before allocating all guard births. -/
def allocation (i : Nat) : Nat :=
  if i<10 then i else if i<14 then i+275 else if i<82 then i-4 else
  if i<150 then i-2 else if i<286 then i-1 else if i<898 then i+3 else
  if i=898 then 78 else if i=899 then 79 else if i=900 then 148 else i

theorem allocation_injective : Function.Injective allocation := by
  intro a b h
  unfold allocation at h
  grind (splits := 40)

theorem fixed_vertex_allocation : allVertexLabels=(List.range 901).map allocation := by decide +kernel

theorem fixed_vertex_labels_fresh : allVertexLabels.Nodup := by
  rw [fixed_vertex_allocation]
  exact (show (List.range 901).Nodup from List.nodup_range).map allocation
    (fun _ _ hne he => hne (allocation_injective he))

theorem fixed_vertex_labels_bounded : ∀ v, v∈allVertexLabels → v<901 := by
  have h : (allVertexLabels.all fun v => decide (v<901))=true := by decide +kernel
  intro v hv
  exact of_decide_eq_true (List.all_eq_true.mp h v hv)

end ConvexUnfolding.SectionC.FixedGuardData
