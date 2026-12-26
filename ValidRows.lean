import VertexDecision.UniversalTimeDarts
import VertexDecision.FrameRecoverSurface

open Bloom.Search.Binary.Gen
open VertexDecision ETR Flare

namespace VertexMachine
noncomputable section
open scoped Classical
set_option maxHeartbeats 800000

def Clean (t : Table) := ∀ i : t.Faces,
  t.rows.get i = (((t.rows.get i).filterMap (Table.decode t.coordinates.length)).map Fin.val) ∧
    (t.rows.get i).length = Flags.mass (t.includes i)

theorem valid_iff_clean (t : Table) :
    t.valid ↔ Clean t ∧ PolyhedralSphere (FaceOn (spatial ∘ t.coordinates.get) t.includes)
      (spatial ∘ t.coordinates.get) t.includes (Rim.byRows t.includes) := by
  constructor
  · intro ok
    refine ⟨?_,FrameRecover.table_sphere t ok⟩
    obtain ⟨P,⟨u,eq,⟨e⟩⟩,_⟩ := ok
    intro i
    rw [Table.atFace u eq,Table.invert,List.length_map,e.length]
    refine ⟨rfl,Eq.symm (Fintype.card_congr (e.node.subtypeEquiv ?_))⟩
    intro j
    rw [Table.includes,Table.atFace u eq,← e.uses i j]
    simp [Fin.val_inj]
  rintro ⟨cl,ok⟩
  let P : Instance := ⟨t.Vertices,t.Faces,inferInstance,inferInstance,
    t.coordinates.get,t.includes,Rim.byRows t.includes⟩
  have hp : P.valid := ok
  have a : 0 < t.rows.length := by
    obtain ⟨f⟩ := hp.face
    exact Nat.zero_lt_of_lt (show Fin t.rows.length from f).isLt
  have b : 0 < t.coordinates.length := by
    have size : 4 ≤ Fintype.card (Fin t.coordinates.length) := ok.size
    rw [Fintype.card_fin] at size
    omega
  let u := t.read ⟨a,b⟩
  have row (i : t.Faces) : (u.row i).map Fin.val = t.rows.get i := (cl i).1.symm
  refine ⟨P,⟨u,?_,⟨⟨Equiv.refl _,Equiv.refl _,fun _ => rfl,?_,?_⟩⟩⟩,hp⟩
  · have eq : ∀ {α : Type} (l : List α), (List.finRange l.length).map l.get = l := by
      intro α l
      apply List.ext_getElem
      · simp
      intro i h k
      simp
    change Table.mk ((List.finRange _).map t.coordinates.get)
      ((List.finRange _).map fun i => (u.row i).map Fin.val) = t
    rw [funext row,eq,eq]
  · intro i j
    change j ∈ u.row i ↔ j.val ∈ t.rows.get i
    rw [← row]
    simp [Fin.val_inj]
  intro i
  change (u.row i).length = Flags.mass (t.includes i)
  rw [← (cl i).2,← row,List.length_map]

end
end VertexMachine
