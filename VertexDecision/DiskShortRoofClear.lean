import VertexDecision.DiskShortRoofStock

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Cap.Links
variable {D E : Type} {m : Dock D E} {M B : ℝ} {t' : D → ℝ} {N : ℕ}
    {u v w : End E} {d f : D}

namespace Stock
variable [Fintype D] (s : Stock m M B t' N) {x : V2} {e j : E}

local notation "L" => s.wire m.s
local notation "G" => s.garden

def loc (v : End E) := (G).pose L (m.G.port v) ((G).pin v)

theorem disk_covers (v : End E) : s.loc v ∈ s.disk (m.G.port v) :=
  ⟨_,(s.jar _).cover _,rfl⟩

theorem in_place (h : x ∈ s.disk d) : x ∈ (G).placed L d :=
  Set.image_mono Set.subset_union_left h

theorem in_wire (ne : e ≠ m.s) (h : x ∈ s.part e) :
    x ∈ (G).pose L (target m e) '' ((G).chip (target m e)).extra := by
  rw [part,fit,ite_eq_right ne,Set.image_comp] at h
  rw [s.loaded ne]
  exact h

theorem on_wire (ne : e ≠ m.s) (h : x ∈ s.part e) : x ∈ (G).placed L (target m e) :=
  Set.image_mono Set.subset_union_right (s.in_wire ne h)

theorem no_pin (out : outward m v) :
    s.loc v ∉ (G).pose L (m.G.port v) '' ((G).chip (m.G.port v)).extra := by
  rintro ⟨y,h,e⟩
  have eq := ((G).intact L _).inj e
  change y = (G).pin v at eq
  subst y
  exact (G).small_zone out (by simp [near]; exact div_nonneg ((G).tp _).le (by norm_num)) h

theorem no_pole (out : outward m v) : s.loc v ∉ s.disk (m.G.port (opp v)) := by
  have z := (joint (s.jar (target m v.1)) (s.wire v.1) ((G).short (target m v.1))).2
  rw [← s.loaded out.1,target_of out] at z
  rintro ⟨y,h,e⟩
  have eq := ((G).intact L _).inj (e.trans ((G).touch L out).symm)
  subst y
  exact z h

theorem alone (ne : d ≠ f) : Disjoint (s.disk d) (s.disk f) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  rcases (G).separate L ne (s.in_place hx) (s.in_place hy) with
    ⟨v,h,rfl,rfl,rfl⟩|⟨v,h,rfl,rfl,rfl⟩
  · exact s.no_pole h hy
  exact s.no_pole h hx

theorem wiring (ne : e ≠ m.s) (nj : j ≠ m.s) (diff : e ≠ j) :
    Disjoint (s.part e) (s.part j) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have a := s.in_wire ne hx
  have b := s.in_wire nj hy
  rcases (G).separate L (fun h => diff (target_inj ne nj h)) (s.on_wire ne hx) (s.on_wire nj hy) with
    ⟨v,h,k,_,rfl⟩|⟨v,h,k,_,rfl⟩
  · rw [k] at a
    exact s.no_pin h a
  rw [k] at b
  exact s.no_pin h b

theorem off_launch (ne : e ≠ m.s) : Disjoint (s.part e) (s.part m.s) := by
  rw [s.root_eq]
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨b,eq,_⟩ := (G).middle L (s.on_wire ne hx) hy
  have a := s.in_wire ne hx
  rw [eq,((G).bare_root _ rfl).1,Set.image_empty] at a
  exact a

theorem clear (diff : e ≠ j) : Disjoint (s.part e) (s.part j) := by
  by_cases ne : e = m.s
  · subst e
    exact (s.off_launch diff.symm).symm
  by_cases nj : j = m.s
  · subst j
    exact s.off_launch diff
  exact s.wiring ne nj diff

end Stock

end VertexDecision.DiskSection.ShortBand.Profile.Roof
