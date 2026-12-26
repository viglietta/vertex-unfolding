import VertexDecision.DiskShortConvexCuts
import VertexDecision.DiskShortConvexShared
import VertexDecision.DiskShortIndexed

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile
open Flare
open Flare.Sections (Form)
open Chart (Cut)

variable (c : Profile) {t : ℝ} {W : V3}

private theorem common_ledge {f : Panel} {i : Index}
    (a : has c.g f (band i)) (b : has c.g f (band (next i))) : f.2 = i := by
  rcases (band_iff c.g f i).mp a with h|h
  · exact h
  rcases (band_iff c.g f (next i)).mp b with eq|eq
  · have ne := (by decide : ∀ i : Index, before i ≠ next i) i
    exact False.elim (ne (h.symm.trans eq))
  rwa [before_next] at eq

private theorem directed_cut (tp : 0 < t) (high : t < c.level.atPt W)
    {f : Panel} {x y : Pt} (arc : Arc c.g x y) (a : has c.g f x) (b : has c.g f y) :
    Cut (c.face t W f.1 f.2) (c.pos t W x) (c.pos t W y) := by
  cases arc with
  | boundary k l ne =>
    rcases f with ⟨s,i⟩
    change s = false ∧ sees c.g i k at a
    change s = false ∧ sees c.g i l at b
    rcases a with ⟨rfl,a⟩
    change Cut (c.lateral t i) (c.anchor k) (c.anchor l)
    rcases a with rfl|rfl <;> rcases b.2 with rfl|rfl
    · exact False.elim (ne rfl)
    · simp only [← c.foot_eq]
      exact c.rim_edge tp i
    · simp only [← c.foot_eq]
      exact (c.rim_edge tp i).symm
    · exact False.elim (ne rfl)
  | spoke j =>
    rcases f with ⟨s,i⟩
    change s = false ∧ _ at a
    rcases a with ⟨rfl,_⟩
    change Cut (c.lateral t i) (c.anchor (orig c.g j)) (c.point t j)
    rw [← c.foot_eq]
    change i = j ∨ next i = j at b
    rcases b with rfl|rfl
    · exact c.first_spoke tp i
    · exact c.second_spoke tp i
  | ledge i =>
    have eq := c.common_ledge a b
    rcases f with ⟨s,j⟩
    change j = i at eq
    subst j
    cases s
    · exact c.upper_edge tp i
    · exact c.crown_edge high i
  | peak j =>
    rcases f with ⟨s,i⟩
    change s = true at a
    subst s
    change i = j ∨ next i = j at b
    rcases b with rfl|rfl
    · exact c.first_peak tp high i
    · exact c.second_peak tp high i

theorem convex (tp : 0 < t) (high : t < c.level.atPt W)
    (f : Panel) (x y : Pt) (e : edge c.g x y) (a : has c.g f x) (b : has c.g f y) :
    ∃ l : Form, l.atPt (c.pos t W x) = 0 ∧ l.atPt (c.pos t W y) = 0 ∧
      ∀ z, has c.g f z → z ≠ x → z ≠ y → 0 < l.atPt (c.pos t W z) := by
  have hit := e.elim (fun k => c.directed_cut tp high k a b)
    (fun k => (c.directed_cut tp high k b a).symm)
  obtain ⟨l,left,right,away⟩ := hit
  exact ⟨l,left,right,fun _ h i j => away _ ((c.indexed f _).mpr ⟨_,h,rfl⟩)
    ((c.pos_inj tp high).ne i) ((c.pos_inj tp high).ne j)⟩

private theorem seam_arc (tp : 0 < t) (high : t < c.level.atPt W)
    (avoid : c.Avoids t W)
    {f g : Panel} {x y : Pt} (fg : f ≠ g) (e : Arc c.g x y)
    (a : has c.g f x) (b : has c.g f y) (d : has c.g g x) (u : has c.g g y) :
    Across (c.face t W f.1 f.2) (c.face t W g.1 g.2) ∨ Across (c.face t W g.1 g.2) (c.face t W f.1 f.2) := by
  cases e with
  | boundary k l ne => exact (fg ((rim_count c.g ne).unique ⟨a,b⟩ ⟨d,u⟩)).elim
  | spoke i =>
    have src (j : Panel) (l : has c.g j (base (orig c.g i))) (r : has c.g j (band i)) :
        j = side i ∨ j = side (before i) :=
      ((band_iff c.g j i).mp r).imp (Prod.ext l.1) (Prod.ext l.1)
    have h : Across (c.lateral t (before i)) (c.lateral t i) := by
      have s := c.lateral_seam tp (before i)
      rw [next_before] at s
      exact s
    rcases src f a b with rfl|rfl <;> rcases src g d u with rfl|rfl
    · exact (fg rfl).elim
    · exact Or.inr h
    · exact Or.inl h
    · exact (fg rfl).elim
  | ledge i =>
    have src (j : Panel) (l : has c.g j (band i)) (r : has c.g j (band (next i))) :
        j = side i ∨ j = cap i := by
      have eq := c.common_ledge l r
      cases h : j.1
      · exact Or.inl (Prod.ext h eq)
      · exact Or.inr (Prod.ext h eq)
    rcases src f a b with rfl|rfl <;> rcases src g d u with rfl|rfl
    · exact (fg rfl).elim
    · exact Or.inl (c.ledge_seam tp avoid i)
    · exact Or.inr (c.ledge_seam tp avoid i)
    · exact (fg rfl).elim
  | peak i =>
    have src (j : Panel) (l : has c.g j tip) (r : has c.g j (band i)) :
        j = cap i ∨ j = cap (before i) :=
      ((band_iff c.g j i).mp r).imp (Prod.ext l) (Prod.ext l)
    have h : Across (c.crown t W (before i)) (c.crown t W i) := by
      have s := c.crown_seam tp high (before i)
      rw [next_before] at s
      exact s
    rcases src f a b with rfl|rfl <;> rcases src g d u with rfl|rfl
    · exact (fg rfl).elim
    · exact Or.inr h
    · exact Or.inl h
    · exact (fg rfl).elim

theorem nonflat (tp : 0 < t) (high : t < c.level.atPt W) (avoid : c.Avoids t W)
    (f g : Panel) (x y : Pt) (fg : f ≠ g) (xy : x ≠ y)
    (a : has c.g f x) (b : has c.g f y) (d : has c.g g x) (u : has c.g g y) :
    Across (c.face t W f.1 f.2) (c.face t W g.1 g.2) ∨ Across (c.face t W g.1 g.2) (c.face t W f.1 f.2) := by
  rcases (shared c.g f g x y fg xy a b d u).1 with e|e
  · exact c.seam_arc tp high avoid fg e a b d u
  · exact c.seam_arc tp high avoid fg e b a u d

end VertexDecision.DiskSection.ShortBand.Profile
