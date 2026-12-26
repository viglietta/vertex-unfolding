import VertexDecision.DiskShortRoofPack

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile.Roof
open Flare StrictTree Branches
open scoped Classical
set_option maxHeartbeats 550000

variable {c : Profile} {t q : ℝ} {W : V3} {o i : Index} {z : V2}

open Cap.Links
variable {D E : Type} {m : Dock D E} {M B : ℝ} {t' : D → ℝ} {N : ℕ}
    {u v w : End E} {d f : D}

variable [Fintype D] (G : Garden m M B t' N) (L : Port M B)
namespace Garden

variable {x : V2}

def seam (d f : D) (x : V2) :=
  ∃ v : End E, outward m v ∧ d = m.G.port v ∧ f = m.G.port (opp v) ∧
    x = G.pose L (m.G.port v) (G.pin v)

theorem through (a : m.away u) (h : x ∈ G.placed L (m.G.port u))
    (fhit : x ∈ G.placed L f) (e : m.G.exit u v) (k : f ∈ m.G.region (opp v)) :
    G.seam L (m.G.port u) f x := by
  obtain ⟨y,p⟩ := G.in_branch L a e k fhit
  rw [e.1] at h
  obtain ⟨z,hz,l⟩ := h
  have eq := (G.intact L _).inj (l.trans p.eq.symm)
  subst z
  have u1 := G.panel (child a e) p.inside hz p.order
  exact ⟨v,child a e,e.1,p.only u1,p.eq.symm.trans (congrArg _ u1)⟩

theorem disjoint_branches (a : m.away u) (e : m.G.exit u v) (k : m.G.exit u w)
    (d₁ : d ∈ m.G.region (opp v)) (d₂ : f ∈ m.G.region (opp w))
    (h : x ∈ G.placed L d) (j : x ∈ G.placed L f) : v = w := by
  obtain ⟨y,p⟩ := G.in_branch L a e d₁ h
  obtain ⟨z,r⟩ := G.in_branch L a k d₂ j
  have eq := e.1.symm.trans k.1
  have t := p.eq
  rw [eq] at t
  have same := (G.intact L _).inj (t.trans r.eq.symm)
  subst z
  have l := p.inside
  unfold pin at l
  rw [eq] at l
  apply G.distinct v w eq
  by_contra bad
  exact Set.disjoint_left.mp ((G.jar _).gap _ _ bad) l r.inside

theorem clear {u : End E} (a : m.away u) (din : d ∈ m.G.region u) (fin : f ∈ m.G.region u)
    (ne : d ≠ f) (h : x ∈ G.placed L d) (j : x ∈ G.placed L f) :
    G.seam L d f x ∨ G.seam L f d x := by
  rcases children_cover m.tree u din with rfl|⟨v,e,d₁⟩
  · obtain ⟨v,e,k⟩ := (children_cover m.tree u fin).resolve_left ne
    exact .inl (G.through L a h j e k)
  rcases children_cover m.tree u fin with rfl|⟨w,k,d₂⟩
  · exact .inr (G.through L a j h e d₁)
  have z := G.disjoint_branches L a e k d₁ d₂ h j
  subst w
  exact clear (child a e).2 d₁ d₂ ne h j
termination_by (m.G.region u).ncard
decreasing_by exact child_smaller m.tree e

end Garden

end VertexDecision.DiskSection.ShortBand.Profile.Roof
