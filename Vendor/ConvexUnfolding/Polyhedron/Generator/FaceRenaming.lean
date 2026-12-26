module

public import ConvexUnfolding.Polyhedron.Generator.HistoryAssociation

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
Injective source-size renaming preserves unordered face keys and literal
payloads. This handles the reference allocator's lower-label shift. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.FaceRenaming
open HistoryPlan CyclicHistory KeyedInterpreter PairedHistory LabelTopology
open FixedGuardConstruction

theorem corners_map (f : Nat → Nat) (t : Labels) :
    corners (mapLabels f t)=(corners t).map f := rfl

def unshift (n v : Nat) : Nat := if v<285 then v else v-n

theorem unshift_shift (n v : Nat) : unshift n (sourceShift n v)=v := by
  by_cases hv : v<285
  · simp [unshift,sourceShift,hv]
  · have hsum : ¬v+n<285 := by omega
    simp [unshift,sourceShift,hv,hsum]

theorem same_map (f : Nat → Nat) {a b : Labels} (h : SameFace a b) :
    SameFace (mapLabels f a) (mapLabels f b) := h.map f

theorem same_shift_iff (n : Nat) (a b : Labels) :
    SameFace (mapLabels (sourceShift n) a) (mapLabels (sourceShift n) b) ↔ SameFace a b := by
  constructor
  · intro h
    have hh := h.map (unshift n)
    have ha : (corners (mapLabels (sourceShift n) a)).map (unshift n)=corners a := by
      simp only [corners,mapLabels,List.map_cons,List.map_nil,unshift_shift]
    have hb : (corners (mapLabels (sourceShift n) b)).map (unshift n)=corners b := by
      simp only [corners,mapLabels,List.map_cons,List.map_nil,unshift_shift]
    rw [ha,hb] at hh
    exact hh
  · exact same_map (sourceShift n)

def renameCell (f : Nat → Nat) (c : Cell) : Cell := ⟨mapLabels f c.labels,c.facet⟩
def renameOperation (f : Nat → Nat) (o : Operation) : Operation := ⟨relabelAddress f o.address,o.birth⟩

theorem renamed_facets (f : Nat → Nat) (cs : List Cell) :
    (cs.map (renameCell f)).map Cell.facet=cs.map Cell.facet := by
  simp only [List.map_map,renameCell,Function.comp_def]

theorem renamed_labels (f : Nat → Nat) (cs : List Cell) :
    (cs.map (renameCell f)).map Cell.labels=(cs.map Cell.labels).map (mapLabels f) := by
  simp only [List.map_map,renameCell,Function.comp_def]

theorem renamed_actions (f : Nat → Nat) (os : List Operation) :
    (os.map (renameOperation f)).map Operation.action=os.map Operation.action := by
  simp only [List.map_map,renameOperation,Operation.action,relabelAddress,Function.comp_def]
  rfl

theorem renamed_addresses (f : Nat → Nat) (os : List Operation) :
    (os.map (renameOperation f)).map Operation.address=
      (os.map Operation.address).map (relabelAddress f) := by
  simp only [List.map_map,renameOperation,Function.comp_def]

theorem renamed_vertices (f : Nat → Nat) (os : List Operation) :
    (os.map (renameOperation f)).map (fun o => o.address.vertex)=
      (os.map (fun o => o.address.vertex)).map f := by
  simp only [List.map_map,renameOperation,relabelAddress,Function.comp_def]

theorem shifted_simple (n : Nat) (cs : List Cell) (hs : Simple cs) :
    Simple (cs.map (renameCell (sourceShift n))) := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  change (corners (mapLabels (sourceShift n) d.labels)).Nodup
  rw [corners_map]
  exact (hs d hd).map (sourceShift n) (fun _ _ hne he => hne (sourceShift_injective n he))

theorem shifted_distinct (n : Nat) (cs : List Cell) (hu : Distinct cs) :
    Distinct (cs.map (renameCell (sourceShift n))) :=
  hu.map (renameCell (sourceShift n)) (fun c d hne he => hne ((same_shift_iff n c.labels d.labels).mp he))

end ConvexUnfolding.SectionC.FaceRenaming
