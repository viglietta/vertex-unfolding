import VertexDecision.OpenArity
import VertexDecision.Listing
import VertexDecision.FinalShape

namespace VertexDecision
open ETR Flare

structure Table where
  coordinates : List Point
  rows : List (List ℕ)

def Indexed.table {f v : ℕ} (u : Indexed f v) : Table :=
  ⟨(List.finRange v).map u.coord,(List.finRange f).map fun i => (u.row i).map Fin.val⟩

def Table.Describes (y : Table) (task : Prop) (bits : ℕ) :=
  ∃ P : Instance, P.restricted ∧ CoordBound P.coord bits ∧ (task ↔ P.unfolds) ∧
    ∃ u : Indexed y.rows.length y.coordinates.length, u.table = y ∧ Nonempty (P.Presents u)

namespace Scan.Listing
variable {α : Type} [Fintype α] [DecidableEq α] (l : Listing α)

theorem order_back : (List.finRange _).map l.names.symm = l.unique := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_finRange,l.length]
  · intro i a b
    rw [List.getElem_map,List.getElem_finRange]
    rfl

end Scan.Listing

namespace Table
variable {F N : Type} [DecidableEq N] (fs : List F) (vs : List N) (x : N → Point)
    (row : F → List N)

def write : Table := ⟨vs.map x,fs.map fun i => (row i).map fun v => vs.idxOf v⟩

omit [DecidableEq N] in
theorem row_length [Fintype N] (ys : List N) (nd : ys.Nodup) :
    ys.length = Flags.mass (fun v => v ∈ ys) := by
  have e := Flags.model (fun v => v ∈ ys) ys.get (List.nodup_iff_injective_get.mp nd)
    (fun v => List.mem_iff_get)
  exact (e.trans (Fintype.card_fin _)).symm

variable [Fintype F] [Fintype N] [DecidableEq F] {task : Prop} {bits : ℕ}
    {adj : N → N → Prop}

def index (f : Scan.Listing F) (v : Scan.Listing N)
    (a : 0 < Fintype.card F) (b : 0 < Fintype.card N) :
    Indexed (Fintype.card F) (Fintype.card N) :=
  ⟨⟨0,a⟩,⟨0,b⟩,fun i => (row (f.names.symm i)).map v.names,x ∘ v.names.symm⟩

theorem indexed (f : Scan.Listing F) (v : Scan.Listing N)
    (a : 0 < Fintype.card F) (b : 0 < Fintype.card N) :
    (index x row f v a b).table = write f.unique v.unique x row := by
  have ea : (List.finRange _).map (x ∘ v.names.symm) = v.unique.map x := by
    rw [← List.map_map,v.order_back]
  have eb := congrArg (List.map (fun i => (row i).map (fun z => v.unique.idxOf z))) f.order_back
  simp only [List.map_map] at eb
  unfold Indexed.table write index
  exact congrArg₂ Table.mk ea (by simp only [List.map_map]; exact eb)

end Table
end VertexDecision
