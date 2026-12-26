import VertexDecision.BypassTable
import VertexDecision.OpenRead
import VertexDecision.HingeGrowth

namespace VertexDecision.Table
open ETR

def hingeFormula (a : Table) :
    Formula (Fin (Hinge.slots a.rows.length a.coordinates.length)) :=
  if h : 0 < a.rows.length ∧ 0 < a.coordinates.length then
    let u := a.read h
    Hinge.encoded u (Hinge.crossingTest (List.finRange _) u.row (List.finRange _))
  else .const false

theorem hingeFormula_ok {a : Table} (ok : a.valid) :
    (a.hasNoncrossing ↔ ∃ w, a.hingeFormula.eval w) ∧
    a.hingeFormula.quadratic (2*a.size+4) ∧
    a.hingeFormula.size ≤ Hinge.totalSize 1 1*a.size^5 ∧
    inputLength a.hingeFormula ≤ Hinge.lengthBound 1*a.size^6 := by
  have valid := ok
  obtain ⟨P,p,_⟩ := ok
  obtain ⟨h,⟨e⟩⟩ := p.read_ok
  rw [hasNoncrossing_iff valid h,hingeFormula,dite_eq_left h]
  let u := a.read h
  have c : CoordBound u.coord a.size := by
    intro i
    unfold u
    rw [e.coord]
    exact p.coords _
  have ar : ∀ i, (u.row i).length ≤ a.size := by
    intro i
    unfold u
    rw [e.length]
    exact p.width _
  have t := Hinge.crossing_ok (List.finRange _) u.row (List.finRange _)
    (adj:=Rim.byRows (uses u.row)) (by simp) (by simp) (fun _ _ => Iff.rfl)
  exact ⟨(Hinge.encoded_iff u _ t (valid.read_injective h)).symm,
    Hinge.encoded_bound u _ c ar (by unfold size; omega) (by unfold size; omega)
      (by unfold size; omega)⟩

end VertexDecision.Table
