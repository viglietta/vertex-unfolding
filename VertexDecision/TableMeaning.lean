import VertexDecision.WriteTable

namespace VertexDecision.Table
open Flare ETR

abbrev Faces (a : Table) := Fin a.rows.length
abbrev Vertices (a : Table) := Fin a.coordinates.length

def includes (a : Table) (f : a.Faces) (v : a.Vertices) :=
  v.val ∈ a.rows.get f

def unfolds (a : Table) := ∃ d : Development
    (FaceOn (spatial ∘ a.coordinates.get) a.includes), d.connected

def Represents (a : Table) (P : Instance) :=
  ∃ u : Indexed a.rows.length a.coordinates.length, u.table = a ∧ Nonempty (P.Presents u)

variable {a : Table} {P : Instance}
variable (u : Indexed a.rows.length a.coordinates.length) (eq : u.table = a)

include eq

theorem atVertex (i : a.Vertices) : a.coordinates.get i = u.coord i := by
  have h : (List.finRange _).map u.coord = a.coordinates := congrArg Table.coordinates eq
  have m := congrArg (fun xs => xs[i.val]?) h
  simpa [List.getElem?_map,List.getElem?_eq_getElem,i.isLt] using m.symm

theorem atFace (i : a.Faces) : a.rows.get i = (u.row i).map Fin.val := by
  have h : (List.finRange _).map (fun f => (u.row f).map Fin.val) = a.rows := congrArg Table.rows eq
  have m := congrArg (fun xs => xs[i.val]?) h
  simpa [List.getElem?_map,List.getElem?_eq_getElem,i.isLt] using m.symm

theorem face_eq (e : P.Presents u) (i : a.Faces) :
    FaceOn (spatial ∘ P.coord) P.uses (e.face i) =
      FaceOn (spatial ∘ a.coordinates.get) a.includes i := by
  rw [e.identifies]
  have inc : a.includes = ETR.uses u.row := by
    funext j z
    apply propext
    rw [includes,atFace u eq]
    simp [ETR.uses,Fin.val_inj]
  rw [inc,show a.coordinates.get = u.coord from funext (atVertex u eq)]
  rfl

omit eq

theorem Represents.iff (ok : a.Represents P) : a.unfolds ↔ P.unfolds := by
  obtain ⟨u,eq,⟨e⟩⟩ := ok
  constructor
  · rintro ⟨d,hd⟩
    exact Branches.transfer e.face.symm (fun i => by
      rw [← face_eq u eq e,Equiv.apply_symm_apply]) d hd
  · rintro ⟨d,hd⟩
    exact Branches.transfer e.face (face_eq u eq e) d hd

theorem Describes.iff {task : Prop} {l : ℕ} (ok : a.Describes task l) :
    task ↔ a.unfolds := by
  obtain ⟨P,_,_,h,r⟩ := ok
  exact h.trans (Represents.iff (a := a) (P := P) r).symm

end VertexDecision.Table
