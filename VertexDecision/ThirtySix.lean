import VertexDecision.TreeHingeDense

noncomputable section
namespace VertexDecision.Variants
open Flare ContactOptions FrameRecover FrameInvariant PolicyPrint

variable {F V : Type} [Fintype F] [Fintype V] {p : V → V3} {u : F → V → Prop}
    {d : Frame F V} {a : V → V → Prop}

theorem points_optional (sphere : PolyhedralSphere (FaceOn p u) p u a)
    (policy : Policy) (t : policy.tree = true) :
    Unfolds policy d p u ↔ Unfolds {policy with points := true} d p u := by
  constructor
  · rintro ⟨D,_,k,_,tree⟩
    obtain ⟨T,full⟩ := tree t
    obtain ⟨E,c,_,_,ok⟩ := StrictTree.dense sphere D policy k full isOpen_univ (Set.mem_univ _)
    have eq : {policy with tree := true,points := true} = {policy with points := true} := by
      cases policy
      dsimp only at t
      simp only [t]
    rw [eq] at ok
    exact ⟨E,c,ok⟩
  exact fun ⟨D,c,k,g,r⟩ => ⟨D,c,k,fun _ => g rfl,r⟩

abbrev DecisionIndex := Bool × Bool × Option (Bool × Bool × Bool)

def Policy.index (b : Policy) : DecisionIndex :=
  (b.faceUp,b.surface,if b.tree then none else some (b.fan,b.planar,b.points))

def representative : DecisionIndex → Policy
  | (b,s,none) => ⟨b,s,false,false,true,true⟩
  | (b,s,some (f,l,q)) => ⟨b,s,f,l,q,false⟩

theorem decision_count : Fintype.card DecisionIndex = 36 := by simp [DecisionIndex]

theorem index_representative (i : DecisionIndex) : (representative i).index = i := by
  rcases i with ⟨a,b,_|⟨c,k,r⟩⟩ <;> rfl

theorem decide_iff (sphere : PolyhedralSphere (FaceOn p u) p u a)
    (policy : Policy) : Unfolds (representative policy.index) d p u ↔ Unfolds policy d p u := by
  rcases policy with ⟨f,s,r,l,q,_|_⟩
  · exact Iff.rfl
  exact (unfold_iff ⟨f,s,r,l,true,true⟩ d p u).trans
    (points_optional sphere ⟨f,s,r,l,q,true⟩ rfl).symm

theorem binary_36 {x : Binary.Word} (ok : Binary.valid x) :
    ∃ print : DecisionIndex → Binary.Word,
      (∀ i, (print i).length ≤ outputBound x.length) ∧
      ∀ policy : Policy, Binary.sat (print policy.index) ↔ Geometric (Binary.surface x) policy := by
  refine ⟨fun i => FrameRecover.print x (representative i),
    fun i => (FrameInvariant.reduction ok (representative i)).2.1,?_⟩
  intro policy
  refine (FrameInvariant.reduction ok (representative policy.index)).2.2.trans ?_
  have h := table_sphere _ (surface_valid ok)
  exact ⟨fun ⟨D,b,f,w⟩ => ⟨D,b,f,(decide_iff h policy).mp w⟩,
    fun ⟨D,b,f,w⟩ => ⟨D,b,f,(decide_iff h policy).mpr w⟩⟩

end VertexDecision.Variants
