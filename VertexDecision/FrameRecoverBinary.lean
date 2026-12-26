import VertexDecision.FrameRecoverSurface

namespace VertexDecision.FrameRecover
open Variants PolicyPrint

def labels {n : ℕ} (h : 0 < n) : Index (Fin n) :=
  ⟨List.finRange n,⟨0,h⟩,by simp⟩

variable (t : Table)

local instance incidence (f : t.Faces) (i : t.Vertices) : Decidable (t.includes f i) := by
  unfold Table.includes
  infer_instance

local instance edges : DecidableRel (Rim.byRows t.includes) := by
  intro x y
  unfold Rim.byRows
  infer_instance

section
variable {m n : ℕ} {α : Type}

@[noinline] def lookup (x : Vector (Vector α m) n) (i : Fin n) (j : Fin m) : α :=
  (x.get i).get j

def freeze (f : Fin n → Fin m → α) :=
  Vector.ofFn (fun i => Vector.ofFn (f i))

theorem lookup_freeze (f : Fin n → Fin m → α) : lookup (freeze f) = f := by
  funext i j
  simp [lookup,freeze,Vector.get]
  rfl

@[noinline] def packed (d : Frame (Fin n) (Fin m)) : Frame (Fin n) (Fin m) :=
  ⟨d.triple,lookup (freeze d.nextTo),lookup (freeze d.around)⟩

theorem packed_eq (d : Frame (Fin n) (Fin m)) : packed d = d := by
  rw [packed,lookup_freeze,lookup_freeze]

end

@[noinline] def via (h : 0 < t.rows.length ∧ 0 < t.coordinates.length)
    (r : Mark t.Faces t.Vertices) (log : Scan.State (Mark t.Faces t.Vertices) Unit) : InputFrame t :=
  let b := corners (labels h.2) t.includes (Rim.byRows t.includes)
    (fun f i j => Scan.visited r log ((f,i,j),true))
  packed (assemble (labels h.1) (labels h.2) t.includes (lookup (freeze b)))

def compute (h : 0 < t.rows.length ∧ 0 < t.coordinates.length) : InputFrame t :=
  let fs := labels h.1
  let vs := labels h.2
  let r := (start fs vs t.includes (Rim.byRows t.includes),true)
  let es := arcs fs vs t.includes (Rim.byRows t.includes)
  let l := budget fs vs t.includes (Rim.byRows t.includes)
  via t h r (Scan.search r es l)

theorem compute_eq (h : 0 < t.rows.length ∧ 0 < t.coordinates.length) :
    compute t h = make (labels h.1) (labels h.2) t.includes (Rim.byRows t.includes) := by
  unfold compute via
  simp only [packed_eq,lookup_freeze]
  rfl

def recover : Option (InputFrame t) :=
  if h : 0 < t.rows.length ∧ 0 < t.coordinates.length then
    some (compute t h)
  else none

theorem success (valid : t.valid) :
    ∃ d, recover t = some d ∧ ∃ D : Direction t.includes (Rim.byRows t.includes), Faithful D d := by
  have ⟨P,q,_⟩ := valid
  obtain ⟨h,_⟩ := q.read_ok
  rw [recover,dite_eq_left h,compute_eq]
  exact ⟨_,rfl,make_correct _ _ _ _ (table_sphere t valid)⟩

def program (x : Binary.Word) (p : Policy) :=
  match recover (Binary.surface x) with
  | none => Binary.reject
  | some d => Compact.program (Binary.surface x) d p

def print (x : Binary.Word) (p : Policy) : Binary.Word :=
  Binary.sentence (program x p).2

def opens (x : Binary.Word) (p : Policy) :=
  ∃ d, recover (Binary.surface x) = some d ∧ answer (Binary.surface x) d p

variable {x : Binary.Word} (valid : Binary.valid x)

theorem shared (x : Binary.Word) (p : Policy) :
    program x (expand (compress p)) = program x p := by
  unfold program
  cases recover (Binary.surface x)
  · rfl
  exact Compact.one_program _ _ _

include valid

theorem surface_valid : (Binary.surface x).valid := by
  obtain ⟨a,rfl,h⟩ := valid
  rwa [Binary.surface_ok]

theorem automatic :
    let a := Binary.surface x
    ∃ d, recover a = some d ∧
      (∃ D : Direction a.includes (Rim.byRows a.includes), Faithful D d) ∧
      ∀ p, Binary.parse (print x p) = program x p ∧
        (print x p).length ≤ outputBound x.length ∧
        (Binary.sat (print x p) ↔ answer a d p) := by
  obtain ⟨d,eq,k⟩ := success _ (surface_valid valid)
  refine ⟨d,eq,k,fun p => ?_⟩
  rw [print,program,eq]
  exact Compact.compressed valid d p

theorem membership (p : Policy) :
    Binary.parse (print x p) = program x p ∧
    (print x p).length ≤ outputBound x.length ∧
    (Binary.sat (print x p) ↔ opens x p) := by
  obtain ⟨d,e,_,k⟩ := automatic valid
  obtain ⟨a,b,c⟩ := k p
  refine ⟨a,b,c.trans ⟨fun m => ⟨d,e,m⟩,?_⟩⟩
  rintro ⟨r,g,v⟩
  obtain rfl := Option.some.inj (g.symm.trans e)
  exact v

end VertexDecision.FrameRecover
