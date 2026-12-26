module

public import ConvexUnfolding.Polyhedron.Generator.FixedAssociation
public import ConvexUnfolding.Polyhedron.Source.SourceRootAdapter

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
The fixed 887-birth keyed history leaves the actual source-root facet intact.
The resulting corner and normal lookups are equal as literal expressions,
including the macro's parameter-times-zero scaffolding. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.FixedSourceBoundary
open ExprSafety CircuitProgram LiteralStellarBirth HistoryPlan CyclicHistory
  KeyedInterpreter DictionaryAlgebra LabelTopology LookupAssociation
  HistoryAssociation FaceRenaming MacroStores FixedGuardData
  FixedGuardConstruction FixedAssociation SourceRootAdapter
open PairedHistory (Cell)

set_option maxRecDepth 20000

theorem paired_step_preserves_head (cs out : List Cell) (o : Operation)
    (hi : 0<o.address.facetIndex) (ho : PairedHistory.step cs o=some out) :
    out[0]?=cs[0]? := by
  unfold PairedHistory.step at ho
  obtain ⟨c,hget,ho⟩ := Option.bind_eq_some_iff.mp ho
  split at ho
  next he =>
    cases Option.some.inj ho
    cases cs with
    | nil => simp at hget
    | cons d ds =>
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : o.address.facetIndex≠0)
      rw [hk]
      rfl
  next he => contradiction

theorem paired_history_preserves_head (cs out : List Cell) (os : List Operation)
    (hi : ∀o, o∈os → 0<o.address.facetIndex)
    (ho : PairedHistory.history cs os=some out) : out[0]?=cs[0]? := by
  induction os generalizing cs with
  | nil => cases Option.some.inj ho; rfl
  | cons o os ih =>
    unfold PairedHistory.history at ho
    obtain ⟨mid,hm,ho⟩ := Option.bind_eq_some_iff.mp ho
    exact (ih mid (fun p hp => hi p (by simp [hp])) ho).trans
      (paired_step_preserves_head cs mid o (hi o (by simp)) hm)

/-- A finite check of the actual descriptor indices. No fixed operation
selects source facet zero. Labels and relief values do not alter the index. -/
theorem fixed_indices_positive (n : Nat) (relief : Nat → Rat) :
    ∀o, o∈fixedOperations n relief → 0<o.address.facetIndex := by
  have hp : (plan.all fun r => decide (0<r.address.facetIndex))=true := by decide +kernel
  intro o ho
  have hm : o.address∈(plan.map Recipe.address).map (relabelAddress (sourceShift n)) := by
    rw [←fixed_operations_addresses n relief]
    exact List.mem_map.mpr ⟨o,ho,rfl⟩
  obtain ⟨a,ha,he⟩ := List.mem_map.mp hm
  obtain ⟨r,hr,he'⟩ := List.mem_map.mp ha
  have hpos := of_decide_eq_true (List.all_eq_true.mp hp r hr)
  rw [←he,←he']
  exact hpos

def rootFacet (env : List Node) : EFacet :=
  ⟨macroRoot0 env,macroRoot1 env,macroRoot2 env,macroNormal0 env⟩

def rootCell (env : List Node) : Cell := ⟨(0,1,2),rootFacet env⟩

theorem seed_head (env : List Node) (n : Nat) :
    (seedCells env n)[0]?=some (rootCell env) := by rfl

theorem fixed_cells_head (env : List Node) (n : Nat) (relief : Nat → Rat)
    (out : List Cell) (ho : PairedHistory.history (seedCells env n) (fixedOperations n relief)=some out) :
    out[0]?=some (rootCell env) :=
  (paired_history_preserves_head _ _ _ (fixed_indices_positive n relief) ho).trans (seed_head env n)

/-- This conclusion is about the actual independent keyed execution, not a
list-history replacement or a value-level simplification of macro roots. -/
theorem fixed_source_face (env : List Node) (n : Nat) (relief : Nat → Rat)
    (last : State)
    (ho : KeyedInterpreter.history (initial env n) (fixedOperations n relief)=some last) :
    readFacet last (0,1,2)=some (rootFacet env) := by
  obtain ⟨out,computed,hpaired,hkey,_,_,_,hframe,_,_,_⟩ := fixed_keyed_association env n relief
  have he : computed=last := Option.some.inj (hkey.symm.trans ho)
  subst computed
  have hm : rootCell env∈out := List.mem_of_getElem? (fixed_cells_head env n relief out hpaired)
  exact hframe.2 (rootCell env) hm

theorem fixed_source_lookups (env : List Node) (n : Nat) (relief : Nat → Rat)
    (last : State)
    (ho : KeyedInterpreter.history (initial env n) (fixedOperations n relief)=some last) :
    last.points 0=some (macroRoot0 env) ∧ last.points 1=some (macroRoot1 env) ∧
      last.points 2=some (macroRoot2 env) ∧ last.normals (0,1,2)=some (macroNormal0 env) :=
  (readFacet_some last (0,1,2) (rootFacet env)).mp (fixed_source_face env n relief last ho)

end ConvexUnfolding.SectionC.FixedSourceBoundary
