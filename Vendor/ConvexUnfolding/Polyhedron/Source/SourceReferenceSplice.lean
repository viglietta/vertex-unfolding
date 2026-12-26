module

public import ConvexUnfolding.Polyhedron.Source.SourceOverlay
public import ConvexUnfolding.Polyhedron.Generator.ReferenceEmission

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Exact unchanged emission order: first source child, 561 retained upper faces,
remaining source children, then 1236 shifted lower faces. -/

@[expose] public section
namespace ConvexUnfolding.SectionD.SourceReferenceSplice
open ConvexUnfolding.SectionC
open ExprSafety LiteralStellarBirth HistoryPlan KeyedInterpreter DictionaryAlgebra
  SourcePlaneLiteral SourceFanGeometry SourceRootedFan SourceReferenceGradients SourceRows SourceOverlay
  LookupAssociation FixedAssociation FixedSourceBoundary SourceRootAdapter
  CircuitProgram SourceConstructor SourceFinitePrecision SourcePlacement SourceHeightCompiler
  ReferenceOrderData ReferenceOrderChecks ReferenceEmission ReorderedEmission
  FixedGuardConstruction FixedGuardData FaceRenaming
open PairedHistory (Cell)

set_option maxRecDepth 20000

/-- This is the actual insert_sources upper/lower placement, not a prefixing
of the whole source fan. The construction also has a total empty-list value. -/
def splice {α : Type u} (fixed source : List α) : List α :=
  source.take 1 ++ (fixed.drop 1).take 561 ++ source.drop 1 ++ fixed.drop 562

theorem retained_partition {α : Type u} (fixed : List α) :
    (fixed.drop 1).take 561 ++ fixed.drop 562=fixed.drop 1 := by
  have h := List.take_append_drop 561 (fixed.drop 1)
  simpa only [List.drop_drop] using h

theorem splice_mem {α : Type u} (fixed source : List α) (a : α) :
    a∈splice fixed source ↔ a∈source ∨ a∈fixed.drop 1 := by
  have hs := congrArg (fun xs : List α => a∈xs) (List.take_append_drop 1 source)
  have hf := congrArg (fun xs : List α => a∈xs) (retained_partition fixed)
  simp only [List.mem_append] at hs hf
  simp only [splice,List.mem_append]
  grind only

theorem splice_map {α : Type u} {β : Type v} (f : α → β) (fixed source : List α) :
    (splice fixed source).map f=splice (fixed.map f) (source.map f) := by
  simp only [splice,List.map_append,List.map_take,List.map_drop]

theorem splice_length {α : Type u} (fixed source : List α)
    (hf : fixed.length=1798) (hs : 0<source.length) :
    (splice fixed source).length=1797+source.length := by
  simp only [splice,List.length_append,List.length_take,List.length_drop,hf]
  omega

def fixedLabels (n : Nat) : List Labels :=
  referenceArray.toList.map (mapLabels (sourceShift n))

def fullLabels (n : Nat) : List Labels := splice (fixedLabels n) (SourceRows.labels 2 285 n)

theorem reference_head : referenceArray.toList[0]?=some (0,1,2) := by rfl

/-- Finite check over the frozen reference list. This only says the first
root is the unique retained fixed face with that unordered key. -/
theorem reference_tail_nonroot :
    ∀q, q∈referenceArray.toList.drop 1 → ¬SameFace q (0,1,2) := by
  have h : (referenceArray.toList.drop 1).all (fun q => decide (¬SameFace q (0,1,2)))=true := by
    decide +kernel
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem fixedLabels_head (n : Nat) : (fixedLabels n)[0]?=some (0,1,2) := by
  simp only [fixedLabels,List.getElem?_map,reference_head,Option.map_some]
  rfl

theorem fixedLabels_length (n : Nat) : (fixedLabels n).length=1798 := by
  simp only [fixedLabels,List.length_map,Array.length_toList,array_sizes.2.1]

theorem fixed_reference_split (n : Nat) :
    ((fixedLabels n).take 562).length=562 ∧
    ((fixedLabels n).drop 562).length=1236 ∧
    (((fixedLabels n).drop 1).take 561).length=561 := by
  simp only [List.length_take,List.length_drop,fixedLabels_length]
  decide

theorem fixedLabels_tail_nonroot (n : Nat) (q : Labels) (hq : q∈(fixedLabels n).drop 1) :
    ¬SameFace q (0,1,2) := by
  rw [fixedLabels,←List.map_drop] at hq
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
  intro he
  have hshift : mapLabels (sourceShift n) (0,1,2)=(0,1,2) := by rfl
  rw [←hshift] at he
  exact reference_tail_nonroot t ht ((same_shift_iff n t (0,1,2)).mp he)

/-- No fixed reference triangle contains a reserved source label. The proof
uses actual fixed dictionary execution and allocation, not a supplied frame
or a numerical scan of a particular source size. -/
theorem fixedLabels_source_free (n i : Nat) (hi : i<n) (q : Labels) (hq : q∈fixedLabels n) :
    285+i∉corners q := by
  obtain ⟨cs,last,_,hkey,hl,_,_,hf,_,_,_⟩ := fixed_keyed_association ([] : List Node) n (fun _ => 0)
  have hlen : cs.length=1798 := by
    have h := congrArg List.length hl
    simpa only [List.length_map,final_face_count] using h
  have href := reorder_frame last cs hlen forward ReferenceEmission.turn hf
  change q∈referenceArray.toList.map (mapLabels (sourceShift n)) at hq
  rw [←referenceCells_labels n cs hlen hl] at hq
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
  exact readFacet_fresh last c.labels c.facet (285+i) (href.2 c hc)
    (SourceLabelAllocation.fixed_source_interval_empty [] n (fun _ => 0) last hkey i hi)

theorem fullLabels_length (n : Nat) : (fullLabels n).length=1798+2*n := by
  rw [fullLabels,splice_length _ _ (fixedLabels_length n) (by rw [labels_length]; omega),labels_length]
  omega

def macroCells (env : List Node) (T L : Nat) (weights : List Nat) (bits : Nat) : List Cell :=
  cells (macroRoot0 env) (macroRoot1 env) (macroRoot2 env) 2 285
    (firstGradient (rootY,0) (sourceHeights T L weights bits))
    (tailGradients (rootY,0) (sourceHeights T L weights bits))

theorem macroCells_facets (env : List Node) (T L : Nat) (weights : List Nat) (bits : Nat) :
    (macroCells env T L weights bits).map Cell.facet=macroSourceFan env T L weights bits := by
  exact cells_facets _ _ _ _ _ _ _

theorem macroCells_labels (env : List Node) (T L : Nat) (weights : List Nat) (bits : Nat) :
    (macroCells env T L weights bits).map Cell.labels=SourceRows.labels 2 285 weights.length := by
  simp only [macroCells,cells_labels,tailGradients_length,sourceHeights_length]

theorem macroCells_frame (env : List Node) (T L : Nat) (weights : List Nat) (bits : Nat)
    (relief : Nat → Rat) (last : State)
    (ho : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief)=some last)
    (hn : NormalExtensional last.normals) :
    Frame (macroOverlay last T L weights bits) (macroCells env T L weights bits) := by
  obtain ⟨h0,h1,h2,_⟩ := fixed_source_lookups env weights.length relief last ho
  exact source_frame last _ _ _ 2 285 _ _ hn h0 h1 h2 (by decide) (by decide)

theorem referenceCells_root (env : List Node) (n : Nat) (relief : Nat → Rat)
    (cs : List Cell) (last : State) (hlen : cs.length=1798)
    (ho : KeyedInterpreter.history (MacroStores.initial env n) (fixedOperations n relief)=some last)
    (hl : cs.map Cell.labels=labels14.map (mapLabels (sourceShift n)))
    (hf : Frame last cs) :
    (referenceCells cs hlen)[0]?=some (rootCell env) := by
  have href := reorder_frame last cs hlen forward ReferenceEmission.turn hf
  have hlabels := referenceCells_labels n cs hlen hl
  have hlen' : (referenceCells cs hlen).length=1798 := reorder_length _ _ _ _
  have hpos : 0<(referenceCells cs hlen).length := by omega
  let c := (referenceCells cs hlen)[0]'hpos
  have hget : (referenceCells cs hlen)[0]?=some c := List.getElem?_eq_getElem hpos
  have hc : c∈referenceCells cs hlen := List.mem_of_getElem? hget
  have hcLabel : c.labels=(0,1,2) := by
    have h := congrArg (fun xs : List Labels => xs[0]?) hlabels
    change ((referenceCells cs hlen).map Cell.labels)[0]?=(fixedLabels n)[0]? at h
    simpa only [List.getElem?_map,hget,Option.map_some,fixedLabels_head,Option.some.injEq] using h
  have hread := href.2 c hc
  change readFacet last c.labels=some c.facet at hread
  rw [hcLabel] at hread
  have hcFacet : c.facet=rootFacet env :=
    Option.some.inj (hread.symm.trans (fixed_source_face env n relief last ho))
  have he : c=rootCell env := by
    change (Cell.mk c.labels c.facet)=(Cell.mk (0,1,2) (rootFacet env))
    rw [hcLabel,hcFacet]
  simpa only [he] using hget

theorem splice_frame (env : List Node) (T L : Nat) (weights : List Nat) (bits : Nat)
    (relief : Nat → Rat) (cs : List Cell) (last : State) (hlen : cs.length=1798)
    (ho : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief)=some last)
    (hl : cs.map Cell.labels=labels14.map (mapLabels (sourceShift weights.length)))
    (hf : Frame last cs) (hN : 0<weights.length) :
    Frame (macroOverlay last T L weights bits)
      (splice (referenceCells cs hlen) (macroCells env T L weights bits)) := by
  have hsource := macroCells_frame env T L weights bits relief last ho hf.1
  have hfixed := reorder_frame last cs hlen forward ReferenceEmission.turn hf
  refine ⟨hsource.1,?_⟩
  intro c hc
  rcases (splice_mem _ _ c).mp hc with hs|hr
  · exact hsource.2 c hs
  · have hcLabel : c.labels∈(fixedLabels weights.length).drop 1 := by
      change c.labels∈(referenceArray.toList.map (mapLabels (sourceShift weights.length))).drop 1
      rw [←referenceCells_labels weights.length cs hlen hl,←List.map_drop]
      exact List.mem_map.mpr ⟨c,hr,rfl⟩
    exact actual_fixed_face_preserved env T L weights bits relief last ho hN c.labels c.facet
      (hfixed.2 c (List.mem_of_mem_drop hr))
      (fixedLabels_tail_nonroot weights.length c.labels hcLabel)

theorem splice_reads (env : List Node) (T L : Nat) (weights : List Nat) (bits : Nat)
    (relief : Nat → Rat) (cs : List Cell) (last : State) (hlen : cs.length=1798)
    (ho : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief)=some last)
    (hl : cs.map Cell.labels=labels14.map (mapLabels (sourceShift weights.length)))
    (hf : Frame last cs) (hN : 0<weights.length) :
    readFaces (macroOverlay last T L weights bits) (fullLabels weights.length)=
      some (splice ((referenceCells cs hlen).map Cell.facet) (macroSourceFan env T L weights bits)) := by
  have h := HistoryAssociation.readFaces_of_frame _ _
    (splice_frame env T L weights bits relief cs last hlen ho hl hf hN)
  simpa only [splice_map,referenceCells_labels weights.length cs hlen hl,
    macroCells_labels,macroCells_facets,fullLabels,fixedLabels] using h

end ConvexUnfolding.SectionD.SourceReferenceSplice
