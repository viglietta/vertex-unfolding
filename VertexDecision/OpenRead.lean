import VertexDecision.OpenRename

noncomputable section
namespace VertexDecision.Instance.Presents
open ETR Flare

variable {f n : ℕ} {u : Indexed f n} {P : Instance}

theorem opens (e : P.Presents u) (hp : P.valid) :
    Rim.Opens (spatial ∘ u.coord) (ETR.uses u.row) (Rim.byRows (ETR.uses u.row)) ↔
    Rim.Opens (spatial ∘ P.coord) P.uses P.adj := by
  have inc : ∀ i j, ETR.uses u.row i j ↔ P.uses (e.face i) (e.node j) := e.uses
  have adj := Rim.byRows_resp e.face e.node inc
  rw [Rim.byRows_eq hp] at adj
  exact Rim.rename e.face e.node inc adj (fun i => congrArg spatial (e.coord i))

theorem inj (e : P.Presents u) (hp : P.valid) : Function.Injective (spatial ∘ u.coord) := by
  intro i j ij
  apply e.node.injective
  apply hp.distinct
  simpa only [Function.comp_apply,e.coord] using ij

end VertexDecision.Instance.Presents

namespace VertexDecision.Table
open Flare ETR

variable {a : Table} {P : Instance}

theorem Represents.opens (p : a.Represents P) (hp : P.valid)
    (h : 0 < a.rows.length ∧ 0 < a.coordinates.length) :
    Rim.Opens (spatial ∘ (a.read h).coord) (uses (a.read h).row)
      (Rim.byRows (uses (a.read h).row)) ↔ Rim.Opens (spatial ∘ P.coord) P.uses P.adj := by
  obtain ⟨h',⟨e⟩⟩ := p.read_ok
  exact e.opens hp

theorem valid.read_injective (v : a.valid)
    (h : 0 < a.rows.length ∧ 0 < a.coordinates.length) :
    Function.Injective (spatial ∘ (a.read h).coord) := by
  obtain ⟨P,r,hp⟩ := v
  obtain ⟨h',⟨e⟩⟩ := r.read_ok
  exact e.inj hp

theorem hasNoncrossing_iff (v : a.valid)
    (h : 0 < a.rows.length ∧ 0 < a.coordinates.length) :
    a.hasNoncrossing ↔ Rim.Opens (spatial ∘ (a.read h).coord) (uses (a.read h).row)
      (Rim.byRows (uses (a.read h).row)) := by
  constructor
  · rintro ⟨P,r,hp,t⟩
    exact (r.opens hp h).mpr t
  intro yes
  obtain ⟨P,r,hp⟩ := v
  exact ⟨P,r,hp,(r.opens hp h).mp yes⟩

theorem Represents.noncrossing (p : a.Represents P) (hp : P.valid) :
    a.hasNoncrossing ↔ Rim.Opens (spatial ∘ P.coord) P.uses P.adj := by
  obtain ⟨h,_⟩ := p.read_ok
  exact (hasNoncrossing_iff ⟨_,p,hp⟩ h).trans (p.opens hp h)

end VertexDecision.Table
