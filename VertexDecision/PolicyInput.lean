import VertexDecision.PolicyTable

namespace VertexDecision.PolicyPrint
open Flare Variants ETR ContactOptions

variable {n m : ℕ} {a : Indexed n m} {P : Instance}

theorem presentation_extreme (e : P.Presents a) (valid : P.valid)
    (D : Development (FaceOn (spatial ∘ a.coord) (uses a.row))) :
    StrictTree.Extreme (uses a.row) (placed _ _ D) := by
  let z := placed (spatial ∘ a.coord) (uses a.row) D
  let g := fun f v => z (e.face.symm f) (e.node.symm v)
  have back (f : P.F) (v : P.N) (h : P.uses f v) :
      uses a.row (e.face.symm f) (e.node.symm v) :=
    (e.uses _ _).mpr (by simpa using h)
  have metric : StrictTree.Metric (spatial ∘ P.coord) P.uses g := by
    intro f i j hi hj
    have h := D.rigid (e.face.symm f) _ _
      ⟨e.node.symm i,back _ _ hi,rfl⟩ ⟨e.node.symm j,back _ _ hj,rfl⟩
    change sq2 (g f i - g f j) = sq3
      (spatial (a.coord (e.node.symm i)) - spatial (a.coord (e.node.symm j))) at h
    rw [e.coord,e.coord,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
    exact h
  have ex := extreme_of_sphere valid metric
  have same (i : Fin n) (v : Fin m) : g (e.face i) (e.node v) = z i v := by
    simp [g]
  intro i v hv
  have r := ex _ _ ((e.uses i v).mp hv)
  have eq : StrictTree.rest P.uses g (e.face i) (e.node v) =
      StrictTree.rest (uses a.row) z i v := by
    ext x
    constructor
    · rintro ⟨w,⟨hw,ne⟩,rfl⟩
      obtain ⟨j,rfl⟩ := e.node.surjective w
      exact ⟨j,⟨(e.uses i j).mpr hw,fun err => ne (congrArg e.node err)⟩,(same i j).symm⟩
    rintro ⟨w,⟨hw,ne⟩,rfl⟩
    exact ⟨e.node w,⟨(e.uses i w).mp hw,fun err => ne (e.node.injective err)⟩,same i w⟩
  rw [eq,same] at r
  exact r

theorem presentation_correct (e : P.Presents a) (valid : P.valid)
    (d : Frame (Fin n) (Fin m)) (p : Policy) :
    Binary.sat (print a d p) ↔ Unfolds p d (spatial ∘ a.coord) (uses a.row) := by
  have inj : Function.Injective (spatial ∘ a.coord) := by
    intro i j h
    apply e.node.injective
    apply valid.distinct
    simpa only [Function.comp_apply,e.coord] using h
  have full : ∀ i, i ∈ List.finRange n := by simp
  have c := compile_iff (List.finRange n) a.row d a.coord a.root full p (fun _ => True)
  simp only [and_true] at c
  rw [print,encode_sat,c,ContactOptions.Printer.correct _ _ full _ _ inj]
  have x : p.canonical.points = p.points := by unfold Policy.canonical; split <;> rfl
  have y : p.canonical.tree = p.tree := by unfold Policy.canonical; split <;> rfl
  unfold ContactOptions.Opens Unfolds
  refine exists_congr fun D => and_congr_right' ?_
  rw [← Variants.normalize p,Accept,x,y]
  exact and_iff_right (presentation_extreme e valid D)

variable (t : Table)

theorem includes_eq (h : 0 < t.rows.length ∧ 0 < t.coordinates.length) :
    uses (t.read h).row = t.includes := by
  funext i v
  apply propext
  change v ∈ (t.rows.get i).filterMap (Table.decode _) ↔ v.val ∈ t.rows.get i
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j,hj,hv⟩
    unfold Table.decode at hv
    split at hv
    · obtain rfl := Option.some.inj hv
      exact hj
    contradiction
  exact fun h => ⟨v.val,h,by simp [Table.decode]⟩

def answer (d : InputFrame t) (p : Policy) :=
  Unfolds p d (spatial ∘ t.coordinates.get) t.includes

theorem valid_table (good : t.valid) (d : InputFrame t) (p : Policy) :
    (emit t d p).length ≤ outputBound (Binary.table t).length ∧
    (Binary.sat (emit t d p) ↔ answer t d p) := by
  obtain ⟨R,presents,valid⟩ := good
  obtain ⟨h,⟨e⟩⟩ := presents.read_ok
  rw [emit,dite_eq_left h,presentation_correct e valid,includes_eq]
  have u := (Binary.table_length t).1
  have deg (v : Fin t.coordinates.length) :
      (star (List.finRange t.rows.length) (t.read h).row v).length ≤ t.rows.length :=
    (List.length_filter_le _ _).trans_eq List.length_finRange
  have n : t.rows.length ≤ (Binary.table t).length := by unfold Table.size at u; omega
  have m : t.coordinates.length ≤ (Binary.table t).length := by unfold Table.size at u; omega
  exact ⟨(print_length _ d p deg (arity_le t h) (coord_le t h)).trans
    (cost_le p (h.1.trans_le n) n m ((rows_le t h).trans u) u n u),Iff.rfl⟩

def translate (x : Binary.Word) (d : InputFrame (Binary.surface x)) (p : Policy) : Binary.Word :=
  emit (Binary.surface x) d p

theorem binary_membership {x : Binary.Word} (valid : Binary.valid x)
    (d : InputFrame (Binary.surface x)) (p : Policy) :
    (translate x d p).length ≤ outputBound x.length ∧
    (Binary.sat (translate x d p) ↔ answer (Binary.surface x) d p) := by
  obtain ⟨a,rfl,h⟩ := valid
  revert d
  unfold translate
  rw [Binary.surface_ok]
  exact fun d => valid_table a h d p

end VertexDecision.PolicyPrint
