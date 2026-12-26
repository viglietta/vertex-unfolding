import VertexDecision.MergeContacts

namespace VertexDecision.Variants.Classes
open Flare FrameRecover FrameInvariant PolicyPrint

abbrev Code := Bool × (Bool ⊕ (Bool × Bool × Bool) ⊕ (Bool × Bool) ⊕ Option Bool)

def code (p : Policy) : Code :=
  (p.faceUp,
    if p.tree then .inl p.surface
    else if p.surface then .inr (.inl (p.fan,p.planar,p.points))
    else if p.fan then .inr (.inr (.inl (p.planar,p.points)))
    else .inr (.inr (.inr (if p.points then none else some p.planar))))

def model : Code → Policy
  | (b,.inl s) => ⟨b,s,false,false,true,true⟩
  | (b,.inr (.inl (f,l,q))) => ⟨b,true,f,l,q,false⟩
  | (b,.inr (.inr (.inl (l,q)))) => ⟨b,false,true,l,q,false⟩
  | (b,.inr (.inr (.inr none))) => ⟨b,false,false,false,true,false⟩
  | (b,.inr (.inr (.inr (some l)))) => ⟨b,false,false,l,false,false⟩

theorem count : Fintype.card Code = 34 := by simp [Code]

theorem onto (i : Code) : code (model i) = i := by
  rcases i with ⟨b,s|⟨f,l,q⟩|⟨l,q⟩|(_|l)⟩ <;> rfl

theorem equivalent {F V : Type} [Fintype F] [Fintype V] {p : V → V3} {u : F → V → Prop}
    {d : Frame F V} {a : V → V → Prop}
    (sphere : PolyhedralSphere (FaceOn p u) p u a) (b : Policy) :
    Unfolds (model (code b)) d p u ↔ Unfolds b d p u := by
  rcases b with ⟨f,s,r,l,q,_|_⟩
  · cases s
    · cases r
      · cases q
        · exact Iff.rfl
        cases l
        · exact Iff.rfl
        exact (planar_optional sphere f).symm
      exact Iff.rfl
    exact Iff.rfl
  exact (decide_iff sphere ⟨f,s,r,l,q,true⟩)

theorem binary {x : Binary.Word} (ok : Binary.valid x) :
    ∃ print : Code → Binary.Word,
      (∀ i, (print i).length ≤ outputBound x.length) ∧
      ∀ b : Policy, Binary.sat (print (code b)) ↔ Geometric (Binary.surface x) b := by
  obtain ⟨f,l,r⟩ := binary_36 ok
  refine ⟨fun i => f (model i).index,fun i => l _,?_⟩
  intro b
  have h := table_sphere _ (surface_valid ok)
  exact (r (model (code b))).trans
    ⟨fun ⟨D,d,g,w⟩ => ⟨D,d,g,(equivalent h b).mp w⟩,
      fun ⟨D,d,g,w⟩ => ⟨D,d,g,(equivalent h b).mpr w⟩⟩

end VertexDecision.Variants.Classes
