import ValidMass

noncomputable section
namespace Flare
open Sections Elimination
open scoped Classical

variable {V F : Type} [Fintype V] [Fintype F] {pos : V → V3} {uses : F → V → Prop}
  {adj : V → V → Prop} (s : PolyhedralSphere (FaceOn pos uses) pos uses adj)
  {f g : F}

include s in
theorem PolyhedralSphere.exposes (h : f ≠ g) :
    ∃ u : Form, ∀ x, uses f x → 0 ≤ u.atPt (pos x) ∧ (u.atPt (pos x) = 0 ↔ uses g x) := by
  by_cases shared : ∃ a, uses f a ∧ uses g a
  · obtain ⟨a,fa,ga⟩ := shared
    by_cases more : ∃ b, a ≠ b ∧ uses f b ∧ uses g b
    · obtain ⟨b,ab,fb,gb⟩ := more
      obtain ⟨edge,only⟩ := s.shared f g a b h ab fa fb ga gb
      obtain ⟨u,ua,ub,k⟩ := s.convex f a b edge fa fb
      refine ⟨u,fun x fx => ?_⟩
      by_cases xa : x = a
      · subst x
        simp [ua,ga]
      by_cases xb : x = b
      · subst x
        simp [ub,gb]
      exact ⟨(k _ fx xa xb).le,fun z => ((k _ fx xa xb).ne' z).elim,
        fun gx => ((only _ fx gx).elim xa xb).elim⟩
    obtain ⟨b,c,bc,e⟩ := s.twoSides a f fa
    obtain ⟨ab,fb⟩ := (e b).mpr (.inl rfl)
    obtain ⟨ac,fc⟩ := (e c).mpr (.inr rfl)
    obtain ⟨u,ua,ub,k⟩ := s.convex f a b ab fa fb
    obtain ⟨v,va,vc,j⟩ := s.convex f a c ac fa fc
    refine ⟨Elimination.add u v 1,fun x fx => ?_⟩
    have ap : (Elimination.add u v 1).atPt (pos x) = u.atPt (pos x) + v.atPt (pos x) := by
      simp [Elimination.add,Form.atPt]
      ring
    rw [ap]
    by_cases xa : x = a
    · subst x
      simp [ua,va,ga]
    have positive : 0 < u.atPt (pos x) + v.atPt (pos x) := by
      by_cases xb : x = b
      · subst x
        rw [ub,zero_add]
        exact j _ fx xa bc
      by_cases xc : x = c
      · subst x
        rw [vc,add_zero]
        exact k _ fx xa xb
      exact add_pos (k _ fx xa xb) (j _ fx xa xc)
    exact ⟨positive.le,fun z => (positive.ne' z).elim,fun gx => (more ⟨x,Ne.symm xa,fx,gx⟩).elim⟩
  refine ⟨⟨0,0,0,1⟩,fun x fx => ?_⟩
  have ng : ¬uses g x := fun gx => shared ⟨x,fx,gx⟩
  simp [Form.atPt,ng]

end Flare
