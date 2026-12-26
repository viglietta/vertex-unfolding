import VertexDecision.DiskCuts
import VertexDecision.DiskShared

noncomputable section
namespace VertexDecision.DiskSection.Chart
open Flare DiskMap
open Flare.Sections (Form)

variable (c : Chart) {t : ℝ} {W : V3}

def pos (t : ℝ) (W : V3) : Pt → V3
  | .inl k => c.anchor k
  | .inr (some j) => c.point t j
  | .inr none => W

def panel (t : ℝ) (W : V3) (f : Panel) := c.face t W f.1 f.2

theorem position_injective (tp : 0 < t) (high : t < c.level.atPt W) :
    Function.Injective (c.pos t W) := by
  rintro (i|(_|i)) (j|(_|j)) eq
  · exact congrArg Sum.inl (c.anchor_injective eq)
  · exact False.elim ((tp.trans high).ne' ((congrArg c.level.atPt eq.symm).trans (c.level_anchor i)))
  · exact False.elim (tp.ne' ((c.level_point j t).symm.trans
      ((congrArg c.level.atPt eq.symm).trans (c.level_anchor i))))
  · exact False.elim ((tp.trans high).ne' ((congrArg c.level.atPt eq).trans (c.level_anchor j)))
  · rfl
  · exact False.elim (high.ne' ((congrArg c.level.atPt eq).trans (c.level_point j t)))
  · exact False.elim (tp.ne' ((c.level_point i t).symm.trans
      ((congrArg c.level.atPt eq).trans (c.level_anchor j))))
  · exact False.elim (high.ne' ((congrArg c.level.atPt eq.symm).trans (c.level_point i t)))
  · exact congrArg (fun k => Sum.inr (some k)) (c.point_injective tp eq)

theorem corners (t : ℝ) (W : V3) :
    c.panel t W = FaceOn (c.pos t W) has := by
  funext f x
  apply propext
  rcases f with ⟨_|_,i⟩
  · change c.lateral t i x ↔ _
    constructor
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨base (orig i),⟨rfl,.inl rfl⟩,(c.foot_eq _).symm⟩
      · exact ⟨base (orig (next i)),⟨rfl,.inr rfl⟩,(c.foot_eq _).symm⟩
      · exact ⟨band i,.inl rfl,rfl⟩
      · exact ⟨band (next i),.inr rfl,rfl⟩
    · rintro ⟨k|(_|j),hk,rfl⟩
      · rcases hk.2 with rfl|rfl
        · exact .inl (c.foot_eq _).symm
        · exact .inr (.inl (c.foot_eq _).symm)
      · cases hk
      · rcases hk with rfl|rfl
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr rfl))
  · change c.crown t W i x ↔ _
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨band i,.inl rfl,rfl⟩
      · exact ⟨band (next i),.inr rfl,rfl⟩
      · exact ⟨tip,rfl,rfl⟩
    · rintro ⟨k|(_|j),hk,rfl⟩
      · cases hk.1
      · exact .inr (.inr rfl)
      · rcases hk with rfl|rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)

theorem used {f : Panel} {q : Pt} (h : has f q) :
    c.panel t W f (c.pos t W q) := by
  rw [c.corners]
  exact ⟨q,h,rfl⟩

private theorem common_ledge {f : Panel} {i : Index}
    (a : has f (band i)) (b : has f (band (next i))) : f.2 = i := by
  rcases (band_iff f i).mp a with h|h
  · exact h
  rcases (band_iff f (next i)).mp b with eq|eq
  · have ne := (by decide : ∀ i : Index, before i ≠ next i) i
    exact False.elim (ne (h.symm.trans eq))
  rwa [before_next] at eq

private theorem directed_cut (tp : 0 < t) (high : t < c.level.atPt W)
    {f : Panel} {x y : Pt} (arc : Arc x y) (a : has f x) (b : has f y) :
    Cut (c.panel t W f) (c.pos t W x) (c.pos t W y) := by
  cases arc with
  | boundary k l ne =>
    rcases f with ⟨s,i⟩
    change s = false ∧ sees i k at a
    change s = false ∧ sees i l at b
    rcases a with ⟨rfl,a⟩
    change Cut (c.lateral t i) (c.anchor k) (c.anchor l)
    rcases a with rfl|rfl <;> rcases b.2 with rfl|rfl
    · exact False.elim (ne rfl)
    · simp only [orig,← c.foot_eq]
      exact c.rim_edge tp i
    · simp only [orig,← c.foot_eq]
      exact (c.rim_edge tp i).symm
    · exact False.elim (ne rfl)
  | spoke j =>
    rcases f with ⟨s,i⟩
    change s = false ∧ _ at a
    rcases a with ⟨rfl,_⟩
    change Cut (c.lateral t i) (c.anchor (node j).origin) (c.point t j)
    rw [← c.foot_eq]
    change i = j ∨ next i = j at b
    rcases b with rfl|rfl
    · exact c.first_spoke tp i
    · exact c.second_spoke tp i
  | ledge i =>
    have eq := common_ledge a b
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
    (f : Panel) (x y : Pt) (e : edge x y) (a : has f x) (b : has f y) :
    ∃ l : Form, l.atPt (c.pos t W x) = 0 ∧ l.atPt (c.pos t W y) = 0 ∧
      ∀ z, has f z → z ≠ x → z ≠ y → 0 < l.atPt (c.pos t W z) := by
  have hit := e.elim (fun k => c.directed_cut tp high k a b)
    (fun k => (c.directed_cut tp high k b a).symm)
  obtain ⟨l,left,right,away⟩ := hit
  exact ⟨l,left,right,fun _ h i j => away _ (c.used h)
    ((c.position_injective tp high).ne i) ((c.position_injective tp high).ne j)⟩

private theorem seam_arc (tp : 0 < t) (high : t < c.level.atPt W)
    (avoid : c.Avoids t W)
    {f g : Panel} {x y : Pt} (fg : f ≠ g) (e : Arc x y)
    (a : has f x) (b : has f y) (d : has g x) (u : has g y) :
    Across (c.panel t W f) (c.panel t W g) ∨ Across (c.panel t W g) (c.panel t W f) := by
  cases e with
  | boundary k l ne => exact (fg ((rim_count ne).unique ⟨a,b⟩ ⟨d,u⟩)).elim
  | spoke i =>
    have src (j : Panel) (l : has j (base (orig i))) (r : has j (band i)) :
        j = side i ∨ j = side (before i) :=
      ((band_iff j i).mp r).imp (Prod.ext l.1) (Prod.ext l.1)
    have h : Across (c.panel t W (side (before i))) (c.panel t W (side i)) := by
      have s := c.lateral_seam tp (before i)
      rw [next_before] at s
      exact s
    rcases src f a b with rfl|rfl <;> rcases src g d u with rfl|rfl
    · exact (fg rfl).elim
    · exact Or.inr h
    · exact Or.inl h
    · exact (fg rfl).elim
  | ledge i =>
    have src (j : Panel) (l : has j (band i)) (r : has j (band (next i))) :
        j = side i ∨ j = cap i := by
      have eq := common_ledge l r
      cases h : j.1
      · exact Or.inl (Prod.ext h eq)
      · exact Or.inr (Prod.ext h eq)
    rcases src f a b with rfl|rfl <;> rcases src g d u with rfl|rfl
    · exact (fg rfl).elim
    · exact Or.inl (c.ledge_seam tp avoid i)
    · exact Or.inr (c.ledge_seam tp avoid i)
    · exact (fg rfl).elim
  | peak i =>
    have src (j : Panel) (l : has j tip) (r : has j (band i)) :
        j = cap i ∨ j = cap (before i) :=
      ((band_iff j i).mp r).imp (Prod.ext l) (Prod.ext l)
    have h : Across (c.panel t W (cap (before i))) (c.panel t W (cap i)) := by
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
    (a : has f x) (b : has f y) (d : has g x) (u : has g y) :
    Across (c.panel t W f) (c.panel t W g) ∨ Across (c.panel t W g) (c.panel t W f) := by
  rcases (shared f g x y fg xy a b d u).1 with e|e
  · exact c.seam_arc tp high avoid fg e a b d u
  · exact c.seam_arc tp high avoid fg e b a u d

structure Geometry (t : ℝ) (W : V3) : Prop where
  distinct : Function.Injective (c.pos t W)
  indexed : c.panel t W = FaceOn (c.pos t W) has
  planar : ∀ f, ∃ l : Form, (∀ x, c.panel t W f x → l.atPt x = 0) ∧
    ∃ x, l.atPt x ≠ 0
  convex : ∀ f x y, edge x y → has f x → has f y →
    ∃ l : Form, l.atPt (c.pos t W x) = 0 ∧ l.atPt (c.pos t W y) = 0 ∧
      ∀ z, has f z → z ≠ x → z ≠ y → 0 < l.atPt (c.pos t W z)
  proper : ∀ f g x, Hull (c.panel t W f) x ∧ Hull (c.panel t W g) x ↔
    Hull (fun y => c.panel t W f y ∧ c.panel t W g y) x
  shared : ∀ f g x y, f ≠ g → x ≠ y → has f x → has f y → has g x → has g y →
    edge x y ∧ ∀ z, has f z → has g z → z = x ∨ z = y
  nonflat : ∀ f g x y, f ≠ g → x ≠ y → has f x → has f y → has g x → has g y →
    Across (c.panel t W f) (c.panel t W g) ∨ Across (c.panel t W g) (c.panel t W f)

theorem geometry (tp : 0 < t) (high : t < c.level.atPt W) (avoid : c.Avoids t W) :
    c.Geometry t W :=
  ⟨c.position_injective tp high,c.corners t W,fun f => c.planar tp high f.1 f.2,
    c.convex tp high,fun f g => c.proper tp high f.1 g.1 f.2 g.2,shared,c.nonflat tp high avoid⟩

end VertexDecision.DiskSection.Chart
