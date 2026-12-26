import VertexDecision.DiskShortRoofArms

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

def pin (v : End E) := (G.jar (m.G.port v)).atPin (G.slot v)
def mark (d : D) := (G.jar d).atPin (G.slot (entry m d))
def pole (d : D) := (G.chip d).pole
def area (d : D) := (G.jar d).full ∪ (G.chip d).extra

include G in
theorem mp : 0 < M := by linarith only [G.big]

include G in
theorem tp (d : D) : 0 < t' d := lt_of_lt_of_le
  (mul_pos (mul_pos (by norm_num) G.mp) G.base) (G.timing.large d)

include G in
theorem short (d : D) : B < 3*t' d/8 := small G.big G.base (G.timing.large d)

theorem count_from (a : outward m v) :
    Fintype.card D - m.depth (m.G.port v) < Fintype.card D - m.depth (m.G.port (opp v)) := by
  have e := outgoing a
  have le : m.depth (m.G.port (opp v)) < m.depth (m.G.port v) := by
    have k := child_smaller m.tree e
    rw [m.depth_eq a.2]
    rw [← m.depth_eq (addressed m (m.G.port v)),arrive] at k
    exact k
  have upper := m.depth_le (m.G.port v)
  omega

def pose (d : D) : V2 → V2 :=
  if _h : (entry m d).1 = m.s then
    if (entry m d).2 then invert (G.pole d) L.b else shift (G.pole d) L.a
  else
    let v := opp (entry m d)
    pose (m.G.port v) ∘ invert (G.pole d) (G.pin v)
termination_by Fintype.card D - m.depth d
decreasing_by
  have e : outward m (opp (entry m d)) := ⟨_h,by simpa using addressed m d⟩
  simpa only [opp_opp,arrive] using count_from e

theorem intact (d : D) : preserve (G.pose L d) := by
  rw [pose]
  split
  · split
    · exact invert_ok _ _
    exact shift_ok _ _
  · exact (intact (m.G.port (opp (entry m d)))).comp (invert_ok _ _)
termination_by Fintype.card D - m.depth d
decreasing_by
  rename_i h
  have e : outward m (opp (entry m d)) := ⟨h,by simpa using addressed m d⟩
  simpa only [opp_opp,arrive] using count_from e

theorem set_root (b : Bool) :
    G.pose L (m.G.port (m.s,b)) =
      if b then invert (G.pole (m.G.port (m.s,b))) L.b else shift (G.pole (m.G.port (m.s,b))) L.a := by
  rw [pose,at_entry (m.root b),dite_eq_left rfl]

theorem set_child (h : outward m v) :
    G.pose L (m.G.port (opp v)) =
      G.pose L (m.G.port v) ∘ invert (G.pole (m.G.port (opp v))) (G.pin v) := by
  rw [pose,at_entry h.2,dite_eq_right (show (opp v).1 ≠ m.s from h.1),opp_opp]

theorem touch (h : outward m v) :
    G.pose L (m.G.port (opp v)) (G.pole (m.G.port (opp v))) =
      G.pose L (m.G.port v) (G.pin v) := by
  rw [G.set_child L h,Function.comp_apply,invert_start]

def placed (d : D) := G.pose L d '' G.area d

theorem root_seat (b : Bool) :
    G.pose L (m.G.port (m.s,b)) (G.pin (m.s,b)) = if b then L.b else L.a := by
  have e : G.pole (m.G.port (m.s,b)) = G.pin (m.s,b) := (G.bare_root _ rfl).2
  rw [G.set_root,← e]
  cases b <;> simp

end Garden

end VertexDecision.DiskSection.ShortBand.Profile.Roof
