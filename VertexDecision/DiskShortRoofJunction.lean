import VertexDecision.DiskShortRoofTree

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Cap.Links
variable {D E : Type} {m : Dock D E} {M B : ℝ} {t' : D → ℝ} {N : ℕ}
    {u v w : End E} {d f : D}

variable {U : Type} [Fintype D]

variable (m : Dock D E) (slot : End E → Index) (A : StrictTree.Tree U)
local notation "Lane" => Deck U E D


omit [Fintype D] in
theorem exterior_alt (e : E) (k : Bool) :
    Seats.exterior (U:=U) m.s (e,k) = if e = m.s then coreStart m.s (.inr k)
      else VertexDecision.Shell.filler e := by
  cases k <;> by_cases h : e = m.s <;> simp [Seats.exterior,coreStart,h]

theorem side_adj (i j : ShortBand.Panel) :
    (tree m slot A).adj (.inr (d,i)) (.inr (f,j)) ↔ d = f ∧ (sideOrder m slot d).adj i j := by
  by_cases e : d = f
  · subst f
    simp only [StrictTree.Tree.adj,tree,stem,ne_eq,not_false_eq_true,true_and,
      reduceCtorEq]
    split_ifs <;> simp_all
  · have z : f ≠ d := Ne.symm e
    simp only [StrictTree.Tree.adj,tree,stem,ne_eq,not_false_eq_true,true_and,
      reduceCtorEq]
    split_ifs <;> simp_all

theorem root_stem (i : CoreFace U E) (j : ShortBand.Panel) :
    stem m slot A (.inr (d,j)) = .inl i ↔
      i = Seats.exterior m.s (entry m d) ∧ j = side (slot (entry m d)) := by
  simp only [stem,sideOrder,home]
  split <;> simp_all [eq_comm]

theorem cross_adj (i : CoreFace U E) (j : ShortBand.Panel) :
    (tree m slot A).adj (.inl i) (.inr (d,j)) ↔
      ∃ v : End E, i = Seats.exterior m.s v ∧ d = m.G.port v ∧ j = side (slot v) := by
  change (_ ∧ stem m slot A (.inl i) = .inr (d,j)) ∨
    (_ ∧ stem m slot A (.inr (d,j)) = .inl i) ↔ _
  rw [root_stem]
  constructor
  · rintro (⟨_,h⟩|⟨_,a,b⟩)
    · rcases i with u|(_|e)
      · contradiction
      · contradiction
      rw [stem] at h
      split at h
      · contradiction
      rename_i ne
      obtain ⟨a,b⟩ := Prod.mk.inj (Sum.inr.inj h)
      refine ⟨source m e,?_,a.symm,b.symm⟩
      simp [Seats.exterior,source,ne,VertexDecision.Shell.filler]
    exact ⟨entry m d,a,(arrive m d).symm,b⟩
  rintro ⟨v,rfl,rfl,rfl⟩
  by_cases a : m.away v
  · exact .inr ⟨by simp [tree],by rw [at_entry a],by rw [at_entry a]⟩
  have ne : v.1 ≠ m.s := by
    rcases v with ⟨e,k⟩
    change e ≠ m.s
    rintro rfl
    exact a (m.root k)
  have z := (direction ne).resolve_right (fun h => a (by simpa using h.2))
  have ex : Seats.exterior (U:=U) m.s v = VertexDecision.Shell.filler v.1 := by
    rw [Seats.exterior,ite_eq_right (fun eq => ne (congrArg Prod.fst eq))]
  rw [ex]
  exact .inl ⟨by simp [tree,VertexDecision.Shell.filler],
    by simp [VertexDecision.Shell.filler,stem,ne,source_of z]⟩

end VertexDecision.DiskSection.ShortBand.Profile.Roof
