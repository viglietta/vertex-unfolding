module

public import ConvexUnfolding.Polyhedron.Generator.FixedGuardConstruction
public import ConvexUnfolding.Polyhedron.Generator.FixedGuardVertices
public import ConvexUnfolding.Polyhedron.Generator.TemplateFaceCoverage

/-!
# Literal point and unordered-face normal stores

Copyright (c) 2026 Robert D. Barish.
SPDX-License-Identifier: Apache-2.0

This interpreter reads the descriptor's ordered parent points from the point
store and its normal from the unordered-face store. It does not use the
certified list index to choose those values. The index is retained only for
the separate list-execution correspondence proof.
-/

@[expose] public section
namespace ConvexUnfolding.SectionC.KeyedInterpreter
open ExprSafety LiteralStellarBirth LiteralStellarHistory HistoryPlan CyclicHistory
open StellarHistoryJet (Birth)

def corners (f : Labels) : List Nat := [f.1,f.2.1,f.2.2]
def SameFace (a b : Labels) : Prop := (corners a).Perm (corners b)
instance (a b : Labels) : Decidable (SameFace a b) := inferInstanceAs
  (Decidable ((corners a).Perm (corners b)))

theorem same_refl (a : Labels) : SameFace a a := List.Perm.refl _
theorem same_symm {a b : Labels} (h : SameFace a b) : SameFace b a := h.symm
theorem same_trans {a b c : Labels} (h : SameFace a b) (g : SameFace b c) : SameFace a c := h.trans g
theorem same_mem {a b : Labels} (h : SameFace a b) (v : Nat) :
    v∈corners a ↔ v∈corners b := h.mem_iff

structure State where
  points : Nat → Option E3
  normals : Labels → Option E3

def putPoint (p : Nat → Option E3) (v : Nat) (value : E3) : Nat → Option E3 :=
  fun q => if q=v then some value else p q

def putNormal (ns : Labels → Option E3) (key : Labels) (value : Option E3) :
    Labels → Option E3 := fun q => if SameFace q key then value else ns q

def NormalExtensional (ns : Labels → Option E3) : Prop :=
  ∀ a b, SameFace a b → ns a=ns b

theorem putNormal_extensional (ns : Labels → Option E3) (key : Labels) (v : Option E3)
    (h : NormalExtensional ns) : NormalExtensional (putNormal ns key v) := by
  intro a b hab
  have he : SameFace a key ↔ SameFace b key :=
    ⟨fun ha => same_trans (same_symm hab) ha,fun hb => same_trans hab hb⟩
  simp only [putNormal]
  by_cases ha : SameFace a key
  · simp [ha,he.mp ha]
  · have hb : ¬SameFace b key := fun hh => ha (he.mpr hh)
    simp only [ha,hb,ite_false]
    exact h a b hab

structure Operation where
  address : Address
  birth : Birth

def Operation.action (o : Operation) : Action := ⟨o.address.facetIndex,o.address.turn,o.birth⟩

def operations (cs : List Coefficients) (relief : Nat → Rat) : Nat → List Recipe → List Operation
  | _,[] => []
  | k,r::rs => ⟨r.address,(coefficientAt cs r.coefficient r.swap).birth (relief k)⟩ ::
      operations cs relief (k+1) rs

theorem operations_actions (cs : List Coefficients) (relief : Nat → Rat) (k : Nat) (rs : List Recipe) :
    (operations cs relief k rs).map Operation.action=actions cs relief k rs := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih => simp only [operations,actions,List.map_cons,Operation.action,ih]

theorem operations_addresses (cs : List Coefficients) (relief : Nat → Rat) (k : Nat) (rs : List Recipe) :
    (operations cs relief k rs).map Operation.address=rs.map Recipe.address := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih => simp only [operations,List.map_cons,ih]

def emitNormals (ns : Labels → Option E3) (parent : Labels) (v : Nat)
    (f : EFacet) (b : Birth) : Labels → Option E3 :=
  putNormal (putNormal (putNormal (putNormal ns parent none)
    (parent.2.1,parent.2.2,v) (some (side0 f b).normal))
    (parent.2.2,parent.1,v) (some (side1 f b).normal))
    (parent.1,parent.2.1,v) (some (side2 f b).normal)

def step (state : State) (o : Operation) : Option State := do
  let p0 ← state.points o.address.parent.1
  let p1 ← state.points o.address.parent.2.1
  let p2 ← state.points o.address.parent.2.2
  let normal ← state.normals o.address.parent
  let f : EFacet := ⟨p0,p1,p2,normal⟩
  return ⟨putPoint state.points o.address.vertex (birthPoint f o.birth),
    emitNormals state.normals o.address.parent o.address.vertex f o.birth⟩

def history : State → List Operation → Option State
  | state,[] => some state
  | state,o::os => do history (←step state o) os

/-- Read the reference face's ordered points and its unordered normal key.
This is the final `reference['faces']` emission operation in build_family. -/
def readFacet (state : State) (f : Labels) : Option EFacet := do
  let p0 ← state.points f.1
  let p1 ← state.points f.2.1
  let p2 ← state.points f.2.2
  let n ← state.normals f
  return ⟨p0,p1,p2,n⟩

def readFaces (state : State) : List Labels → Option (List EFacet)
  | [] => some []
  | f::fs => do return (←readFacet state f)::(←readFaces state fs)

end ConvexUnfolding.SectionC.KeyedInterpreter
