import VertexDecision.WriteTable

namespace VertexDecision

def Table.Small (a : Table) (b : ℕ) :=
  a.rows.length + 330489 ≤ 543784*b ∧
  a.coordinates.length + 185670 ≤ 305505*b

namespace DiskSection.Alg.Data
variable {A B D E F : Type} [DecidableEq A] [DecidableEq B] [DecidableEq D]
    [DecidableEq E] [DecidableEq F] [Fintype (Site A B D)] [Fintype (Tile F D)]
    {a : Data A B D E F} {vs : List (A ⊕ B)} {task : Prop} {bits : ℕ}

theorem listed_length {U : Type} [Fintype U] [DecidableEq U]
    {l : List U} (d : l.Nodup) (h : ∀ i, i ∈ l) : l.length = Nat.card U := by
  have e : l.toFinset = Finset.univ := Finset.eq_univ_of_forall
    (fun x => List.mem_toFinset.mpr (h x))
  rw [← List.toFinset_card_of_nodup d,e,Finset.card_univ,Nat.card_eq_fintype_card]

theorem Result.count (ok : a.Result vs task bits) :
    (a.serialize vs).rows.length = Nat.card (Tile F D) ∧
    (a.serialize vs).coordinates.length = Nat.card (Site A B D) := by
  exact ⟨(List.length_map _).trans (listed_length a.tiles_once ok.faces),
    (List.length_map _).trans (listed_length (a.names_once vs) ok.vertices)⟩

end DiskSection.Alg.Data
end VertexDecision
