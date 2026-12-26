import VertexDecision.OutputTable
import VertexDecision.RecordProbe

namespace VertexDecision.Table
open ETR

variable {F N : Type} [Fintype F] [Fintype N] [DecidableEq F] [DecidableEq N]
    (fs : List F) (vs : List N) (x : N → Point) (row : F → List N)
    {task : Prop} {bits : ℕ} {adj : N → N → Prop}

theorem write_ok (fAll : ∀ i, i ∈ fs) (vAll : ∀ i, i ∈ vs)
    (fd : fs.Nodup) (vd : vs.Nodup) (r : ∀ i, (row i).Nodup)
    (c : CoordBound x bits) (enc : Encodes task x (fun i j => j ∈ row i) adj) :
    (write fs vs x row).Describes task bits := by
  let P : Instance := ⟨N,F,inferInstance,inferInstance,x,fun i j => j ∈ row i,adj⟩
  let f : Scan.Listing F := ⟨fs,fAll⟩
  let v : Scan.Listing N := ⟨vs,vAll⟩
  have a : P.valid := enc.1
  have b : 0 < Fintype.card F := Fintype.card_pos_iff.mpr a.face
  have d : 0 < Fintype.card N := lt_of_lt_of_le (by decide : 0 < 4) a.size
  have ef : f.unique = fs := List.dedup_eq_self.mpr fd
  have ev : v.unique = vs := List.dedup_eq_self.mpr vd
  have out := indexed x row f v b d
  rw [ef,ev] at out
  refine ⟨P,⟨a,enc.2.1,enc.2.2.1⟩,c,enc.2.2.2,?_⟩
  have fl : (write fs vs x row).rows.length = Fintype.card F :=
    (List.length_map _).trans ((congrArg List.length ef.symm).trans f.length)
  have vl : (write fs vs x row).coordinates.length = Fintype.card N :=
    (List.length_map _).trans ((congrArg List.length ev.symm).trans v.length)
  rw [fl,vl]
  refine ⟨_,out,⟨⟨f.names.symm,v.names.symm,fun _ => rfl,?_,?_⟩⟩⟩
  · intro i j
    change j ∈ (row (f.names.symm i)).map v.names ↔ v.names.symm j ∈ row (f.names.symm i)
    rw [List.mem_map]
    exact ⟨by rintro ⟨z,m,rfl⟩; simpa using m,fun h => ⟨_,h,v.names.apply_symm_apply _⟩⟩
  · intro i
    exact (List.length_map v.names).trans (row_length _ (r _))

end VertexDecision.Table
namespace VertexDecision.DiskSection.Alg.Data

variable {A B D E F : Type} [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [DecidableEq E] [DecidableEq F] (a : Data A B D E F) (vs : List (A ⊕ B))

def serialize : Table :=
  Table.write a.tiles (a.names vs) (a.outputPoint (a.names vs)) a.outputRow

variable [Fintype (Site A B D)] [Fintype (Tile F D)] {a vs} {task : Prop} {bits : ℕ}

theorem Result.describe (h : a.Result vs task bits) :
    (a.serialize vs).Describes task bits := by
  obtain ⟨_,q⟩ := h.correct
  exact Table.write_ok _ _ _ _ h.faces h.vertices a.tiles_once (a.names_once vs)
    h.rows h.coords q

end VertexDecision.DiskSection.Alg.Data
