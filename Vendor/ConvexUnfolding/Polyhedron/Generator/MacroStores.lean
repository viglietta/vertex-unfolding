module

public import ConvexUnfolding.Polyhedron.Generator.FaceRenaming

/-! Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0
The actual fourteen macro points and twenty-four macro normals initialize the
keyed stores. Their association is derived from the literal register/face
layout, for every source-size shift, without an initial correctness premise. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroStores
open ExprSafety CircuitProgram LiteralStellarBirth HistoryPlan CyclicHistory KeyedInterpreter
  DictionaryAlgebra LabelTopology LookupAssociation FaceRenaming FixedGuardConstruction FixedGuardData
open PairedHistory (Cell)

def baseCells (env : List Node) : List Cell :=
  (MacroCircuitData.faces.zip (MacroCircuitLift.normals env)).map fun (f,n) =>
    ⟨mapLabels rootLabel f,
      ⟨(MacroCircuitLift.points env)[f.1]?.getD MacroCircuitLift.zeroPoint,
       (MacroCircuitLift.points env)[f.2.1]?.getD MacroCircuitLift.zeroPoint,
       (MacroCircuitLift.points env)[f.2.2]?.getD MacroCircuitLift.zeroPoint,n⟩⟩

def seedCells (env : List Node) (n : Nat) : List Cell :=
  (baseCells env).map (renameCell (sourceShift n))

theorem base_labels (env : List Node) : (baseCells env).map Cell.labels=macroLabels := by rfl
theorem base_facets (env : List Node) : (baseCells env).map Cell.facet=MacroCircuitLift.facets env := by
  simp only [baseCells,MacroCircuitLift.facets,List.map_map,Function.comp_def]

theorem seed_labels (env : List Node) (n : Nat) :
    (seedCells env n).map Cell.labels=macroLabels.map (mapLabels (sourceShift n)) := by
  rw [seedCells,renamed_labels,base_labels]

theorem seed_facets (env : List Node) (n : Nat) :
    (seedCells env n).map Cell.facet=MacroCircuitLift.facets env := by
  rw [seedCells,renamed_facets,base_facets]

theorem base_simple (env : List Node) : Simple (baseCells env) := by
  have h : (macroLabels.all fun f => decide ((corners f).Nodup))=true := by decide +kernel
  intro c hc
  have hm : c.labels∈macroLabels := by
    rw [←base_labels env]
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp h c.labels hm)

theorem base_distinct (env : List Node) : Distinct (baseCells env) := by
  have h : macroLabels.Pairwise (fun a b => ¬SameFace a b) := by decide +kernel
  rw [←base_labels env] at h
  exact List.pairwise_map.mp h

theorem seed_simple (env : List Node) (n : Nat) : Simple (seedCells env n) :=
  shifted_simple n (baseCells env) (base_simple env)

theorem seed_distinct (env : List Node) (n : Nat) : Distinct (seedCells env n) :=
  shifted_distinct n (baseCells env) (base_distinct env)

def normalTable : List Cell → Labels → Option E3
  | [],_ => none
  | c::cs,q => if SameFace q c.labels then some c.facet.normal else normalTable cs q

theorem normalTable_extensional (cs : List Cell) : NormalExtensional (normalTable cs) := by
  induction cs with
  | nil => intro a b h; rfl
  | cons c cs ih => exact putNormal_extensional (normalTable cs) c.labels (some c.facet.normal) ih

theorem normalTable_lookup (cs : List Cell) (c : Cell) (hu : Distinct cs) (hc : c∈cs) :
    normalTable cs c.labels=some c.facet.normal := by
  induction cs with
  | nil => simp at hc
  | cons d cs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hu
    rcases List.mem_cons.mp hc with rfl | hc
    · simp [normalTable,same_refl]
    · have hne : ¬SameFace c.labels d.labels := fun h => hhead c hc (same_symm h)
      simpa [normalTable,hne] using ih htail hc

def initialPoints (env : List Node) (n : Nat) (v : Nat) : Option E3 :=
  if v<10 then (MacroCircuitLift.points env)[v]?
  else if 285+n≤v ∧ v<289+n then (MacroCircuitLift.points env)[v-275-n]?
  else none

def initial (env : List Node) (n : Nat) : State :=
  ⟨initialPoints env n,normalTable (seedCells env n)⟩

theorem point_count (env : List Node) : (MacroCircuitLift.points env).length=14 := by
  simp only [MacroCircuitLift.points,List.length_map]
  rfl

theorem initial_root (env : List Node) (n i : Nat) (hi : i<14) :
    initialPoints env n (sourceShift n (rootLabel i))=
      some ((MacroCircuitLift.points env)[i]?.getD MacroCircuitLift.zeroPoint) := by
  have hil : i<(MacroCircuitLift.points env).length := by rw [point_count]; exact hi
  have hget := List.getElem?_eq_getElem hil
  by_cases hlow : i<10
  · have hsmall : i<285 := by omega
    simp [initialPoints,rootLabel,sourceShift,hlow,hsmall,hget]
  · have hbig : ¬i+275<285 := by omega
    have hnsmall : ¬i+275+n<10 := by omega
    have hrange : 285+n≤i+275+n ∧ i+275+n<289+n := by omega
    have hinverse : i+275+n-275-n=i := by omega
    simp [initialPoints,rootLabel,sourceShift,hlow,hbig,hnsmall,hrange,hinverse,hget]

theorem initial_domain (env : List Node) (n : Nat) :
    PointDomain (initial env n) (macroVertices.map (sourceShift n)) := by
  intro v
  by_cases hlow : v<10
  · have hi : v<(MacroCircuitLift.points env).length := by rw [point_count]; omega
    have hg := List.getElem?_eq_getElem hi
    have hm : v∈macroVertices.map (sourceShift n) := by
      simp [macroVertices,sourceShift]
      omega
    simp [initial,initialPoints,hlow,hg,hm]
  · by_cases hrange : 285+n≤v ∧ v<289+n
    · have hi : v-275-n<(MacroCircuitLift.points env).length := by rw [point_count]; omega
      have hg := List.getElem?_eq_getElem hi
      have hm : v∈macroVertices.map (sourceShift n) := by
        simp [macroVertices,sourceShift]
        omega
      simp [initial,initialPoints,hlow,hrange,hg,hm]
    · have hm : v∉macroVertices.map (sourceShift n) := by
        simp [macroVertices,sourceShift]
        omega
      simp [initial,initialPoints,hlow,hrange,hm]

theorem raw_faces (env : List Node) :
    (MacroCircuitData.faces.zip (MacroCircuitLift.normals env)).map Prod.fst=MacroCircuitData.faces := by rfl

theorem raw_face_bounds : ∀ f, f∈MacroCircuitData.faces → f.1<14 ∧ f.2.1<14 ∧ f.2.2<14 := by
  have h : (MacroCircuitData.faces.all fun f => decide (f.1<14 ∧ f.2.1<14 ∧ f.2.2<14))=true := by decide +kernel
  intro f hf
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)

theorem initial_frame (env : List Node) (n : Nat) : Frame (initial env n) (seedCells env n) := by
  refine ⟨normalTable_extensional _,?_⟩
  intro c hc
  have hnormal := normalTable_lookup (seedCells env n) c (seed_distinct env n) hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨⟨f,normal⟩,hzip,rfl⟩ := List.mem_map.mp hd
  have hface : f∈MacroCircuitData.faces := by
    rw [←raw_faces env]
    exact List.mem_map.mpr ⟨(f,normal),hzip,rfl⟩
  obtain ⟨h0,h1,h2⟩ := raw_face_bounds f hface
  exact (readFacet_some _ _ _).mpr ⟨initial_root env n f.1 h0,initial_root env n f.2.1 h1,
    initial_root env n f.2.2 h2,hnormal⟩

end ConvexUnfolding.SectionC.MacroStores
