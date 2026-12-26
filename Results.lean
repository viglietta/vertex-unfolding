import IntegerFamily
import ValidGate

noncomputable section
namespace VertexUnfolding
open Flare Relation VertexDecision VertexDecision.Binary VertexDecision.Trace.Build
open scoped Classical

def unfoldsWithFaceReflectionsAndVertexCrossings {F : Type}
    (face : F → V3 → Prop) (k : ℕ) : Prop :=
  ∃ place : F → V3 → V2,
    (∀ f x y, face f x → face f y →
      sq2 (place f x - place f y) = sq3 (x - y)) ∧
    (∀ f g, f ≠ g → Disjoint
      (interior (polygon (face f) (place f))) (interior (polygon (face g) (place g)))) ∧
    ∃ color : F → Fin k, ∀ f g, color f = color g →
      ReflTransGen (fun a b => ∃ p, face a p ∧ face b p ∧ place a p = place b p) f g

theorem linear_lower_bound_with_reflections_and_crossings (n : ℕ) :
    ∃ (z : Stack.Slot n → ℤ × ℤ × ℤ)
      (uses : Stack.Sheet n → Stack.Slot n → Prop) (adj : Stack.Slot n → Stack.Slot n → Prop),
      let p := ETR.spatial ∘ z
      let face := FaceOn p uses
      PolyhedralSphere face p uses adj ∧
      Fintype.card (Stack.Sheet n) = 26*n + 54 ∧
      (∀ f, Fintype.card {x // uses f x} ≤ 12) ∧
      unfoldsWithFaceReflectionsAndVertexCrossings face (26*n + 54) ∧
      (∀ k, unfoldsWithFaceReflectionsAndVertexCrossings face k → 2*n + 2 ≤ k) ∧
      ¬unfoldsWithFaceReflectionsAndVertexCrossings face 1 := by
  obtain ⟨z,u,a,s,c,t,⟨D,h⟩,bound,_⟩ := integer_vertex_unfolding_family n
  let face := FaceOn (ETR.spatial ∘ z) u
  have lower (k : ℕ) (w : unfoldsWithFaceReflectionsAndVertexCrossings face k) :
      2*n + 2 ≤ k := by
    obtain ⟨place,rigid,apart,paths⟩ := w
    let E : Development face := {
      place := place
      rigid := rigid
      apart := apart
      retained := fun f g => ∃ p, face f p ∧ face g p ∧ place f p = place g p
      contact := fun _ _ hp => hp }
    exact bound E k paths
  refine ⟨z,u,a,s,c,t,⟨D.place,D.rigid,D.apart,D.transfer h⟩,lower,?_⟩
  intro w
  have := lower 1 w
  omega

open Complexity VertexMachine VertexMachine.Universal VertexDecision.Variants

theorem input_checks :
    InP Binary.valid ∧ InP boundedIncidence ∧ InP exactBounds :=
  ⟨Check.validT.inP, Check.restrictedT.inP,
    exact_bit.inP⟩

theorem vertex_unfolding_all_64_variants :
    Fintype.card Policy = 64 ∧
    ∀ p : Policy,
      CompleteLanguage (fun w => Binary.valid w ∧ language p w) ∧
      CompleteLanguage (fun w => Binary.valid w ∧
        ((∀ i, Flags.mass ((Binary.surface w).includes i) ≤ 12) ∧
          ∀ v, Flags.mass (fun i => (Binary.surface w).includes i v) ≤ 25) ∧ language p w) ∧
      CompleteLanguage (fun w => agreement w ∧ language p w) := by
  refine ⟨policy_count,fun p => ⟨total_on Check.validT.bit (all_64_complete.2 p).1, ?_,
    agreement_total p⟩⟩
  have h := total_on (D := boundedIncidence) Check.restrictedT.bit (all_64_incidence.2 p)
  simpa only [boundedIncidence,and_assoc] using h

theorem same_reduction :
    ∃ f : Complexity.Word → Complexity.Word, PolyTime f ∧ ∀ w,
      Binary.valid (f w) ∧
      (∀ i, Flags.mass ((Binary.surface (f w)).includes i) ≤ 12) ∧
      (∀ v, Flags.mass (fun i => (Binary.surface (f w)).includes i v) ≤ 25) ∧
      (∃ v, Flags.mass (fun i => (Binary.surface (f w)).includes i v) = 25) ∧
      ∀ p : Policy, Binary.sat w ↔ language p (f w) := by
  obtain ⟨f,t,k⟩ := shared_reduction
  refine ⟨f,t,fun w => ?_⟩
  obtain ⟨⟨v,s,r⟩,e⟩ := exact_incidence (k w).1
  exact ⟨v,s,r,e,(k w).2⟩

end VertexUnfolding
