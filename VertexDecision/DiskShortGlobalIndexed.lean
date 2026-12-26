import VertexDecision.DiskShortGlobalProper
import VertexDecision.DiskShortConvex

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Global
open Flare Flare.Sections Separation DiskArms

variable {F D : Type} {M q : ℝ} {walls : F → V3 → Prop} {rim : D → Fin 3 → V3}
    {rank : D → ℝ} {b : Batch D} {g : D → Fin 3} {W : D → V3}

variable (h : Global M q walls rim rank b g W)
include h

omit h in
theorem at_panel (d : D) (p : Panel) (x : V3) :
    faces b g W walls (.inr (d,p)) x ↔
      ∃ i, has (g d) p i ∧ (profile b g d).pos (b.t d) (W d) i = x :=
  (profile b g d).indexed p x

theorem base_only (f : F) (d : D) (i : Pt)
    (atWall : walls f ((profile b g d).pos (b.t d) (W d) i)) :
    ∃ k, i = base k := by
  rw [Profile.position] at atWall
  obtain ⟨k,eq⟩ := h.core_only f d _ atWall
  cases i with
  | inl j => exact ⟨j,rfl⟩
  | inr j => cases eq

theorem equal_disk {d e : D} {i j : Pt}
    (eq : (profile b g d).pos (b.t d) (W d) i = (profile b g e).pos (b.t e) (W e) j) :
    d = e := by
  rw [Profile.position,Profile.position] at eq
  by_contra ne
  exact h.disjoint ne _ (.vertex ⟨_,rfl⟩) (.vertex ⟨_,eq.symm⟩)

theorem injective :
    Function.Injective (fun p : D × Pt => (profile b g p.1).pos (b.t p.1) (W p.1) p.2) := by
  rintro ⟨d,i⟩ ⟨e,j⟩ eq
  have same := h.equal_disk (d := d) (e := e) (i := i) (j := j) eq
  subst e
  exact Prod.ext rfl ((profile b g d).pos_inj (h.valid.positive d) (h.works d).high eq)

theorem nonflat (core : ∀ f j x y, f ≠ j → x ≠ y → walls f x → walls f y →
      walls j x → walls j y → Across (walls f) (walls j) ∨ Across (walls j) (walls f))
    (f j : F ⊕ D × Panel) (x y : V3) (fg : f ≠ j) (ne : x ≠ y)
    (fx : faces b g W walls f x) (fy : faces b g W walls f y)
    (gx : faces b g W walls j x) (gy : faces b g W walls j y) :
    Across (faces b g W walls f) (faces b g W walls j) ∨
      Across (faces b g W walls j) (faces b g W walls f) := by
  rcases f with f|⟨d,p⟩ <;> rcases j with j|⟨e,k⟩
  · exact core f j x y (fun h => fg (congrArg Sum.inl h)) ne fx fy gx gy
  · exact .inl (h.cross_panel f e k ne fx fy gx gy)
  · exact .inr (h.cross_panel j d p ne gx gy fx fy)
  obtain ⟨i,hi,rfl⟩ := (at_panel (b:=b) (g:=g) (W:=W) (walls:=walls) d p x).mp fx
  obtain ⟨j,hj,rfl⟩ := (at_panel (b:=b) (g:=g) (W:=W) (walls:=walls) d p y).mp fy
  obtain ⟨u,hu,eu⟩ := (at_panel (b:=b) (g:=g) (W:=W) (walls:=walls) e k _).mp gx
  obtain ⟨v,hv,ev⟩ := (at_panel (b:=b) (g:=g) (W:=W) (walls:=walls) e k _).mp gy
  have ed := h.equal_disk eu
  subst e
  have ui := (profile b g d).pos_inj (h.valid.positive d) (h.works d).high eu
  have vj := (profile b g d).pos_inj (h.valid.positive d) (h.works d).high ev
  subst u v
  exact (profile b g d).nonflat (h.valid.positive d) (h.works d).high (h.works d).avoids
    p k i j (fun a => fg (by rw [a]))
    (fun a => ne (congrArg ((profile b g d).pos (b.t d) (W d)) a)) hi hj hu hv

end VertexDecision.DiskSection.ShortBand.Global
