import VertexMachine.Basic
open Bloom.Search.Binary.Gen
open Complexity ConvexUnfolding SectionI.Reg SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open VertexDecision ETR
namespace VertexMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option Elab.async false

def certificate {f v : ℕ} (u : Indexed f v) :=
  Binary.sentence ((basic u).rename (VertexDecision.number f v))

theorem print_basic : Fast original fun x => certificate (view x) := by
  refine ((allVars access).code.cat (basicT access)).change fun x => ?_
  rw [certificate,Binary.sentence,renamed]
  rfl

theorem certificate_iff (x : Good) : Binary.unfolds (original x) ↔ Binary.sat (certificate (view x)) := by
  rw [original,Binary.table_unfolds,certificate,Binary.sentence_sat,Formula.rename_iff]
  have q := (Table.membership x.property).2.2.2
  rw [Table.formula,dite_eq_left (positive x),Indexed.formula,Formula.rename_iff] at q
  exact q.trans (exists_congr fun w => Emitter.program_eval (view x).input w)

def Reduces (p : Word → Prop) :=
  ∃ t : Word → Word, PolyTime t ∧ ∀ w, Binary.valid w → (p w ↔ Binary.sat (t w))

theorem reduce_valid {p : Word → Prop} {g : Good → Word}
    (t : Fast original g) (e : ∀ x, p (original x) ↔ Binary.sat (g x)) :
    Reduces p := by
  obtain ⟨f,c,h⟩ := t
  refine ⟨f,c,?_⟩
  rintro _ ⟨b,rfl,v⟩
  exact (e ⟨b,v⟩).trans (by rw [← h ⟨b,v⟩];rfl)

theorem free_membership : Reduces Binary.unfolds :=
  reduce_valid print_basic certificate_iff


end
end VertexMachine
