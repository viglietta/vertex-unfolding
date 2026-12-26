import VertexMachine.Hinge
import VertexDecision.LinkBound
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false
variable {A B : Type} {w : A → Word} {u : B → Word} {f v : A → ℕ}
  {a : (x : A) → Indexed (f x) (v x)}
  {i j : (x : A) → Fin (v x)} {g h : (x : A) → Fin (f x)}

open Hinge

theorem stepT (s : Access w a) :
    ClauseTime w (varId f v) fun x =>
      build (List.finRange (f x)) (a x).row (a x).coord (a x).root (byLink (a x)) := by
  unfold build
  apply andT
  · exact (basicT s).change fun x => (mapped (varId f v x) Sum.inl (basic (a x))).symm
  exact andT (rootedT s) (checksT s)

theorem print_link : Fast original fun x => Binary.sentence x.val.hingeFormula := by
  have size := (allVars access).add (access.verts.mul (access.faces.mul access.faces))
  refine (size.code.cat (stepT access)).change fun x => ?_
  rw [VertexDecision.Table.hingeFormula,dite_eq_left (positive x)]
  simp only [Binary.sentence,encoded,renamed]
  rfl

theorem link_membership : Reduces Binary.hasNoncrossing := by
  apply reduce_valid print_link
  intro x
  rw [original,Binary.table_opens,Binary.sentence_sat]
  exact (VertexDecision.Table.hingeFormula_ok x.property).1

theorem upper_machines :
    ∃ g h : Word → Word, PolyTime g ∧ PolyTime h ∧
      ∀ x, Binary.valid x →
        (Binary.unfolds x ↔ Binary.sat (g x)) ∧
        (Binary.hasNoncrossing x ↔ Binary.sat (h x)) := by
  obtain ⟨g,p,e⟩ := free_membership
  obtain ⟨h,q,r⟩ := link_membership
  exact ⟨g,h,p,q,fun x a => ⟨e x a,r x a⟩⟩


end
end VertexMachine
