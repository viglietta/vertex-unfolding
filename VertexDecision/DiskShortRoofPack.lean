import VertexDecision.DiskShortRoofRange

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

structure Local (d f : D) (x y : V2) : Prop where
  eq : G.pose L d y = x
  bound : ‖y-G.pole d‖ ≤ 162002*M*t' d
  low : (f = d ∧ y ∈ G.area d) ∨ y.2+3*t' d/8 < (G.mark d).2

def Packed (u : End E) : Prop :=
  ∀ f ∈ m.G.region u, ∀ x ∈ G.placed L f, ∃ y, G.Local L (m.G.port u) f x y

structure Branch (v : End E) (f : D) (x y : V2) : Prop where
  eq : G.pose L (m.G.port v) y = x
  inside : y ∈ near (t' (m.G.port v)) (G.pin v)
  order : (G.pin v).2 ≤ y.2
  only : y = G.pin v → f = m.G.port (opp v)

variable {G L} {x y : V2}

theorem Local.higher (h : G.Local L d f x y) : y.2 ≤ (G.pole d).2 := by
  rcases h.low with a|a
  · exact G.high d _ a.2
  linarith only [a,G.above d,G.tp d]

theorem Local.attached (h : G.Local L d f x y) (e : y = G.pole d) : f = d := by
  rcases h.low with a|a
  · exact a.1
  rw [e] at a
  linarith only [a,G.above d,G.tp d]

theorem Local.branch (h : G.Local L (m.G.port (opp v)) f x y) (w : outward m v) :
    G.Branch L v f x (invert (G.pole (m.G.port (opp v))) (G.pin v) y) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [← h.eq,G.set_child L w,Function.comp_apply]
  · change ‖G.pin v + (G.pole (m.G.port (opp v)) - y) - G.pin v‖ ≤ _
    rw [add_sub_cancel_left,norm_sub_rev]
    exact h.bound.trans (G.shrink w)
  · simp only [invert,Prod.snd_add,Prod.snd_sub]
    exact le_add_of_nonneg_right (sub_nonneg.mpr h.higher)
  exact fun e => h.attached ((invert_ok _ _).inj (e.trans (invert_start _ _).symm))

theorem Branch.induce (h : G.Branch L v f x y) (out : outward m v) :
    G.Local L (m.G.port v) f x y := by
  refine ⟨h.eq,?_,.inr (G.clearance out h.inside)⟩
  have g := G.within _ _ (G.pin_on v)
  have z : ‖y-G.pin v‖ ≤ t' (m.G.port v)/8 := h.inside
  exact (norm_sub_le_norm_sub_add_norm_sub y (G.pin v) _).trans
    ((add_le_add z g).trans (by linarith only [mul_le_mul_of_nonneg_right G.big (G.tp (m.G.port v)).le,G.tp (m.G.port v)]))

variable (G L)

theorem packed {u : End E} (a : m.away u) : G.Packed L u := by
  intro f hf x hx
  rcases children_cover m.tree u hf with rfl|⟨v,e,hv⟩
  · obtain ⟨y,h,rfl⟩ := hx
    have z := G.within _ _ h
    exact ⟨y,rfl,by linarith only [z,mul_pos G.mp (G.tp (m.G.port u))],.inl ⟨rfl,h⟩⟩
  have out := child a e
  obtain ⟨y,h⟩ := packed out.2 _ hv x hx
  rw [e.1]
  exact ⟨_,(h.branch out).induce out⟩
termination_by (m.G.region u).ncard
decreasing_by exact child_smaller m.tree e

theorem in_branch (a : m.away u) (e : m.G.exit u v) (k : f ∈ m.G.region (opp v))
    (hit : x ∈ G.placed L f) : ∃ y, G.Branch L v f x y := by
  have out := child a e
  obtain ⟨y,h⟩ := G.packed L out.2 _ k x hit
  exact ⟨_,h.branch out⟩

end Garden

end VertexDecision.DiskSection.ShortBand.Profile.Roof
