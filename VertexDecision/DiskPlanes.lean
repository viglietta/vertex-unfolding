import VertexDecision.DiskCrown

noncomputable section
namespace VertexDecision.DiskSection.Chart
open Flare Flare.Sections

variable (c : Chart) {t : ℝ} {W : V3}

theorem horizontal {t : ℝ} (tp : 0 < t) (i : Index) :
    (c.point t i).1 ≠ (c.point t (next i)).1 := by
  intro eq
  rw [← c.place_vertex tp,← c.place_vertex tp] at eq
  simp only [place,world] at eq
  exact distinct (c.ratio_pos tp).le c.ratio i
    (mul_left_cancel₀ (c.scale_pos tp).ne' (mul_left_cancel₀ c.sign_ne (add_left_cancel eq)))

theorem rate_change (i : Index) : (c.rate (next i)).1 ≠ (c.rate i).1 := by
  have mp : 0 < c.M := by linarith only [c.big]
  change c.sign*c.vx _ ≠ c.sign*c.vx _
  rcases c.alternating i with ⟨l,r⟩|⟨r,l⟩
  · exact (show c.sign*c.vx i < c.sign*c.vx (next i) by linarith only [l,r,mp]).ne'
  · exact (show c.sign*c.vx (next i) < c.sign*c.vx i by linarith only [l,r,mp]).ne

def combineForm (l m : Form) (k r : ℝ) : Form :=
  ⟨l.a+k*m.a,l.b+k*m.b,l.c+k*m.c,l.d+k*m.d+r⟩

theorem combine_eval (l m : Form) (k r : ℝ) (x : V3) :
    (combineForm l m k r).atPt x = l.atPt x+k*m.atPt x+r := by
  simp [combineForm,Form.atPt]
  ring

def tiltForm (l : Form) (t : ℝ) (v : V3) : Form :=
  let k := l.atPt v/(t-c.level.atPt v)
  combineForm l c.level k (-k*t)

theorem tilt_at (l : Form) (t : ℝ) (v : V3) (ne : t ≠ c.level.atPt v) :
    (c.tiltForm l t v).atPt v = 0 := by
  simp only [tiltForm,combine_eval]
  have id := div_mul_cancel₀ (l.atPt v) (sub_ne_zero.mpr ne)
  linarith only [id]

theorem tilt_level (l : Form) (t : ℝ) (v x : V3) (eq : c.level.atPt x = t) :
    (c.tiltForm l t v).atPt x = l.atPt x := by
  simp only [tiltForm,combine_eval,eq]
  ring

def through (a b : V3) : Form :=
  ⟨a.2.1-b.2.1,b.1-a.1,0,b.2.1*a.1-b.1*a.2.1⟩

theorem through_eval (a b x : V3) :
    (through a b).atPt x = Plane.det (project b-project a) (project x-project a) := by
  simp [through,Form.atPt,Plane.det,project]
  ring

theorem parallel (l : Form) (i : Index) (t : ℝ) :
    (c.gap i+t)*(l.atPt (c.foot (next i))-l.atPt (c.foot i)) =
      c.gap i*(l.atPt (c.point t (next i))-l.atPt (c.point t i)) := by
  rw [c.point_gap i t,sub_eq_iff_eq_add.mp (c.foot_gap i)]
  simp [Form.atPt]
  ring

def panelPlane (t : ℝ) (i : Index) :=
  c.tiltForm (through (c.point t i) (c.point t (next i))) t (c.foot i)

def crownPlane (t : ℝ) (W : V3) (i : Index) :=
  c.tiltForm (through (c.point t i) (c.point t (next i))) t W

theorem line_zero (t : ℝ) (i : Index) (w : V3) :
    let l := c.tiltForm (through (c.point t i) (c.point t (next i))) t w
    l.atPt (c.point t i) = 0 ∧ l.atPt (c.point t (next i)) = 0 := by
  simp only [c.tilt_level _ _ _ _ (c.level_point _ _),through_eval]
  simp [Plane.det,mul_comm]

theorem panel_zero (tp : 0 < t) (i : Index) (x : V3) (hx : c.lateral t i x) :
    (c.panelPlane t i).atPt x = 0 := by
  let l := c.panelPlane t i
  have a : l.atPt (c.foot i) = 0 := c.tilt_at _ _ _ (by rw [c.level_foot]; exact tp.ne')
  have h : l.atPt (c.point t i) = 0 ∧ l.atPt (c.point t (next i)) = 0 :=
    c.line_zero t i _
  have b := c.parallel l i t
  rw [a,h.1,h.2,sub_self,mul_zero,sub_zero] at b
  rcases hx with rfl|rfl|rfl|rfl
  · exact a
  · exact (mul_eq_zero.mp b).resolve_left (add_pos_of_nonneg_of_pos (c.gap_nonnegative i) tp).ne'
  · exact h.1
  · exact h.2

theorem crown_zero (high : t < c.level.atPt W) (i : Index) (x : V3) (hx : c.crown t W i x) :
    (c.crownPlane t W i).atPt x = 0 := by
  rcases hx with rfl|rfl|rfl
  · exact (c.line_zero _ _ _).1
  · exact (c.line_zero _ _ _).2
  · exact c.tilt_at _ _ _ high.ne

theorem off_plane (tp : 0 < t) (i : Index) (W : V3) :
    (c.crownPlane t W i).atPt (c.point t (next (next i))) ≠ 0 := by
  rw [crownPlane,c.tilt_level _ _ _ _ (c.level_point _ _),through_eval]
  exact c.nonflat_section tp i

theorem lateral_seam (tp : 0 < t) (i : Index) :
    Across (c.lateral t i) (c.lateral t (next i)) :=
  ⟨c.panelPlane t i,c.panel_zero tp i,_,Or.inr (Or.inr (Or.inr rfl)),
    c.off_plane tp i (c.foot i)⟩

theorem crown_seam (tp : 0 < t) (high : t < c.level.atPt W) (i : Index) :
    Across (c.crown t W i) (c.crown t W (next i)) :=
  ⟨c.crownPlane t W i,c.crown_zero high i,_,Or.inr (Or.inl rfl),
    c.off_plane tp i W⟩

def Avoids (t : ℝ) (W : V3) := ∀ i, (c.panelPlane t i).atPt W ≠ 0

theorem ledge_seam (tp : 0 < t) (avoid : c.Avoids t W) (i : Index) :
    Across (c.lateral t i) (c.crown t W i) :=
  ⟨c.panelPlane t i,c.panel_zero tp i,W,Or.inr (Or.inr rfl),avoid i⟩

theorem planar (tp : 0 < t) (high : t < c.level.atPt W) (b : Bool) (i : Index) :
    ∃ l : Form, (∀ x, c.face t W b i x → l.atPt x = 0) ∧ ∃ x, l.atPt x ≠ 0 := by
  cases b
  · exact ⟨_,c.panel_zero tp i,_,c.off_plane tp i (c.foot i)⟩
  · exact ⟨_,c.crown_zero high i,_,c.off_plane tp i W⟩

end VertexDecision.DiskSection.Chart
