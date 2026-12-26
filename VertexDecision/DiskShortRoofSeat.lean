import VertexDecision.DiskShortRoofStage

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Profile.Path

variable {s : Path c t W o z} {D : ShortBand.Panel → Pt → V2}

def shape (c : Profile) (D : ShortBand.Panel → Pt → V2) (f : ShortBand.Panel) :=
  convexHull ℝ (StrictTree.corners (has c.g) D f)

theorem shape_on (i : Index) : seat c D i ∈ shape c D (side i) :=
  subset_convexHull ℝ _ ⟨shoulder c i,⟨rfl,.inl rfl⟩,rfl⟩

theorem other_panels (h : Stage s D) (j : Fin 11 × Bool) {f : ShortBand.Panel}
    (ne : f ≠ side (label o j)) : shape c D f ⊆ s.other j := by
  obtain ⟨u,rfl⟩ := (order_bij o).2 f
  rw [shape,h.laid.polygon]
  intro x hx
  by_cases eq : u.1 = j.1
  · left
    rcases u with ⟨a,b⟩
    rcases j with ⟨k,r⟩
    change a = k at eq
    subst k
    rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) b with
      rfl|rfl|rfl|rfl <;> cases r
    · exact (ne rfl).elim
    · exact .inl (.inl hx)
    · exact .inl (.inl hx)
    · exact .inl (.inr hx)
    · exact .inl (.inr hx)
    · exact .inr hx
    · exact .inr hx
    exact (ne rfl).elim
  right
  refine ⟨_,eq,?_⟩
  rcases u with ⟨a,b⟩
  rcases (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) b with
      rfl|rfl|rfl|rfl
  · exact .inl (.inl hx)
  · exact .inl (.inr hx)
  · exact .inr (.inl hx)
  exact .inr (.inr hx)

theorem first (o : Index) : label o (0,false) = o := by
  apply Fin.ext
  simp [label,beginAt,Nat.mod_eq_of_lt o.isLt]

theorem home (o : Index) : (tree o).root = side o :=
  congrArg side (first o)

structure Places (c : Profile) (D : ShortBand.Panel → Pt → V2) (o : Index) (t : ℝ) (z : V2) : Prop where
  free : ∀ i f, f ≠ side i → Disjoint (DiskStrict.square t (seat c D i)) (shape c D f)
  apart : ∀ i j, i ≠ j → Disjoint (DiskStrict.square t (seat c D i)) (DiskStrict.square t (seat c D j))
  low : ∀ i, i ≠ o → ∀ y ∈ DiskStrict.square t (seat c D i), y.2 < z.2
  above : z.2+3*t/8 < (seat c D o).2
  peak : ∀ i, triangle c i → ∀ y ∈ shape c D (side i),
    y.2 ≤ (seat c D i).2 ∧ (y.2 = (seat c D i).2 → y = seat c D i)

theorem Stage.places (h : Stage s D) (near : c.Close t) (ok : c.C.Valid q) (tp : 0 < t) :
    Places c D o t z := by
  have safe := h.safe near ok tp
  refine ⟨?_,?_,?_,?_,fun _ => h.peak tp⟩
  · intro i f ne
    obtain ⟨j,rfl⟩ := (labels o).2 i
    exact (safe j).misses.mono_right (other_panels h j ne)
  · intro i j ne
    obtain ⟨a,rfl⟩ := (labels o).2 i
    obtain ⟨b,rfl⟩ := (labels o).2 j
    exact (safe a).separate (safe b) (fun e => ne (congrArg _ e))
  · intro i ne
    obtain ⟨a,rfl⟩ := (labels o).2 i
    exact (safe a).lower (fun e => ne ((congrArg _ e).trans (first o)))
  have rise := Corner.margin (safe (0,false)).assigned (near.margins ok tp)
  have a : (s.part 0).a.2+3*t/8 < (seat c D (label o (0,false))).2 := rise.rise
  rwa [s.first,first] at a

end VertexDecision.DiskSection.ShortBand.Profile.Roof
