import VertexDecision.PolicyNames

namespace VertexDecision.PolicyPrint.Compact
open Flare Variants ETR

variable {n b : ℕ}

def live (x : Formula (Fin n)) := count (names (prune x))

def reduce (x : Formula (Fin n)) : Formula (Fin (live x)) :=
  (prune x).mapVars (dense (names (prune x)))

theorem reduce_sat (x : Formula (Fin n)) :
    (∃ w, (reduce x).eval w) ↔ (∃ y, x.eval y) :=
  (dense_iff (prune x)).trans (exists_congr fun y => prune_eval y x)

theorem reduce_bound {x : Formula (Fin n)} (q : x.quadratic b) :
    (reduce x).quadratic b ∧ (reduce x).size ≤ x.size ∧ live x ≤ n := by
  obtain ⟨e,u⟩ := Formula.mapVars_preserve (dense (names (prune x))) (prune x) b
  exact ⟨u.mpr (prune_quad q),e.trans_le (prune_size x),count_le _⟩

theorem reduce_length (x : Formula (Fin n)) :
    (Binary.sentence (reduce x)).length ≤ (Binary.sentence x).length := by
  simp only [Binary.sentence,Binary.unary,List.length_append,List.length_replicate]
  exact Nat.add_le_add (Nat.add_le_add (count_le _) le_rfl)
    ((map_body (dense_le _) (prune x)).trans (prune_length x))

def program (a : Table) (d : InputFrame a) (p : Policy) : Binary.Input :=
  if h : 0 < a.rows.length ∧ 0 < a.coordinates.length then
    let i := a.read h
    let f := numbered (build (List.finRange a.rows.length) i.row d i.coord i.root p)
    ⟨live f,reduce f⟩
  else Binary.reject

def emitSmall (a : Table) (d : InputFrame a) (p : Policy) : Binary.Word :=
  Binary.sentence (program a d p).2

theorem compact_table (a : Table) (d : InputFrame a) (p : Policy) :
    (emitSmall a d p).length ≤ (emit a d p).length ∧
    (Binary.sat (emitSmall a d p) ↔ Binary.sat (emit a d p)) := by
  unfold emitSmall program emit
  by_cases h : 0 < a.rows.length ∧ 0 < a.coordinates.length
  · rw [dite_eq_left h,dite_eq_left h]
    refine ⟨reduce_length _,?_⟩
    rw [Binary.sentence_sat,print,encode,Binary.sentence_sat]
    exact reduce_sat _
  rw [dite_eq_right h,dite_eq_right h]
  exact ⟨le_rfl,Iff.rfl⟩

theorem one_program (a : Table) (d : InputFrame a) (p : Policy) :
    program a d (expand (compress p)) = program a d p := by
  rw [round_trip_policy]
  rcases p with ⟨x,y,z,e,u,_|_⟩ <;> rfl

def binary (x : Binary.Word) (d : InputFrame (Binary.surface x)) (p : Policy) :=
  emitSmall (Binary.surface x) d p

theorem compressed {x : Binary.Word} (valid : Binary.valid x)
    (d : InputFrame (Binary.surface x)) (p : Policy) :
    Binary.parse (binary x d p) = program (Binary.surface x) d p ∧
    (binary x d p).length ≤ outputBound x.length ∧
    (Binary.sat (binary x d p) ↔ answer (Binary.surface x) d p) := by
  obtain ⟨sz,ok⟩ := compact_table (Binary.surface x) d p
  obtain ⟨len,h⟩ := binary_membership valid d p
  exact ⟨Binary.input_ok _,sz.trans len,ok.trans h⟩

theorem table_resources (a : Table) (d : InputFrame a) (p : Policy)
    (h : 0 < a.rows.length ∧ 0 < a.coordinates.length) :
    (program a d p).1 ≤ slots a.rows.length a.coordinates.length ∧
    (program a d p).2.quadratic (2*a.size+4) ∧
    (program a d p).2.size ≤ cost p a.rows.length
      (corners (List.finRange a.rows.length) (a.read h).row) a.size a.rows.length := by
  let i := a.read h
  let fs := List.finRange a.rows.length
  let f := build fs i.row d i.coord i.root p
  have deg (v : Fin a.coordinates.length) : (star fs i.row v).length ≤ a.rows.length :=
    (List.length_filter_le _ _).trans_eq List.length_finRange
  have e := bound_build fs i.row d deg i.coord i.root p (arity_le a h) (coord_le a h)
  have sz := e.small
  rw [show fs.length = a.rows.length from List.length_finRange] at sz
  obtain ⟨size,q⟩ := f.preserve (index a.rows.length a.coordinates.length) (2*a.size+4)
  obtain ⟨u,v,w⟩ := reduce_bound (q.mpr e.quad)
  rw [program,dite_eq_left h]
  exact ⟨w,u,v.trans (size.trans_le sz)⟩

end VertexDecision.PolicyPrint.Compact
