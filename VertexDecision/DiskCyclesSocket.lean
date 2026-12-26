import VertexDecision.DiskSocket
import VertexDecision.DiskCycles

noncomputable section
namespace VertexDecision.Cap.Outline
open Flare DiskMap
open scoped Classical

variable {V T P B U : Type} {r : T}
variable (L : Outline V T P) (special : P) (sel : Nonroot r → Fin 3)
variable (order : Ordinary P sel → Bool) (chart : Chart P sel)
variable [Fintype P] [Fintype T]
variable (C : Walls.Base L.perm B U) (count : Fintype.card T + 2 = Fintype.card (Option P))

theorem old_edges_iff (x y : CoreV V P B sel) :
    L.shellEdge special sel order chart C count (original sel x) (original sel y) ↔
      L.coreEdge special sel order C count x y := by
  refine ⟨L.old_edges special sel order chart C count x y,?_⟩
  intro e
  rcases x with x|x <;> rcases y with y|y
  · rcases e with p|⟨d,u,v,g,e,f⟩
    · exact .inl p
    cases u with
    | inr _ => contradiction
    | inl i =>
      cases v with
      | inr _ => contradiction
      | inl j =>
        have n : i ≠ j := fun h => irreflexive _ (h ▸ g)
        refine .inr ⟨d,DiskMap.base ((chart d).symm i),DiskMap.base ((chart d).symm j),
          .inl (.boundary _ _ ((chart d).symm.injective.ne n)),?_,?_⟩
        · simpa only [Glue.place,mount,standard,Equiv.refl_apply,DiskMap.base,
            Equiv.apply_symm_apply] using e
        · simpa only [Glue.place,mount,standard,Equiv.refl_apply,DiskMap.base,
            Equiv.apply_symm_apply] using f
  · exact e
  · exact e
  · exact e

theorem shell_circuit
    (hc : ∀ f, Circuit (L.coreUses special sel order C count f) (L.coreEdge special sel order C count))
    (f : IndexF U P sel) :
    Circuit (L.shellUses special sel order chart C count f) (L.shellEdge special sel order chart C count) := by
  rcases f with f|⟨d,g⟩
  · exact (hc f).map (original sel) (original_inj sel)
      (L.shell_original special sel order chart C count f)
      (L.old_edges_iff special sel order chart C count)
  · refine (circuit g).map (onDisk sel chart d) ?_
      (L.shell_added special sel order chart C count d g) ?_
    · intro i j e
      exact (Glue.disjoint_places _ (mount_disjoint sel chart) (Sum.inl.inj e)).2
    · intro i j
      exact ⟨L.disk_edges special sel order chart C count d i j,fun e => .inr ⟨d,i,j,e,rfl,rfl⟩⟩

end VertexDecision.Cap.Outline
