import VertexDecision.DiskShortMetricHull

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile
open Flare Flare.Sections
open Chart (through through_eval combine_eval)

variable (c : Profile) {t : ℝ} {W : V3}

theorem parallel (l : Form) (i : Index) (t : ℝ) :
    (c.gap i+t)*(l.atPt (c.foot (next i))-l.atPt (c.foot i)) =
      c.gap i*(l.atPt (c.point t (next i))-l.atPt (c.point t i)) := by
  rw [c.point_gap i t,sub_eq_iff_eq_add.mp (c.foot_gap i)]
  simp [Form.atPt]
  ring

def panelPlane (t : ℝ) (i : Index) :=
  c.C.tiltForm (through (c.point t i) (c.point t (next i))) t (c.foot i)

def crownPlane (t : ℝ) (W : V3) (i : Index) :=
  c.C.tiltForm (through (c.point t i) (c.point t (next i))) t W

theorem line_zero (t : ℝ) (i : Index) (w : V3) :
    let l := c.C.tiltForm (through (c.point t i) (c.point t (next i))) t w
    l.atPt (c.point t i) = 0 ∧ l.atPt (c.point t (next i)) = 0 := by
  simp only [c.C.tilt_level _ _ _ _ (c.level_point _ _),through_eval]
  simp [Plane.det,mul_comm]

theorem panel_zero (tp : 0 < t) (i : Index) (x : V3) (hx : c.lateral t i x) :
    (c.panelPlane t i).atPt x = 0 := by
  let l := c.panelPlane t i
  have a : l.atPt (c.foot i) = 0 := c.C.tilt_at _ _ _ (by rw [c.level_foot]; exact tp.ne')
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
  · exact c.C.tilt_at _ _ _ high.ne

theorem off_plane (tp : 0 < t) (i : Index) (W : V3) :
    (c.crownPlane t W i).atPt (c.point t (next (next i))) ≠ 0 := by
  rw [crownPlane,c.C.tilt_level _ _ _ _ (c.level_point _ _),through_eval]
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


variable {q T : ℝ}

theorem plane_diff (t T a b : ℝ) (i : Index) :
    (c.panelPlane t i).atPt (c.C.world 0 a T) -
      (c.panelPlane t i).atPt (c.C.world 0 b T) =
      ((c.point t (next i)).1-(c.point t i).1)*(a-b) := by
  simp only [panelPlane,Chart.tiltForm,combine_eval,Chart.world_level]
  generalize (through (c.point t i) (c.point t (next i))).atPt (c.foot i) /
    (t-c.C.level.atPt (c.foot i)) = u
  simp [through,Form.atPt,Chart.world]
  ring

theorem grid_avoids (tp : 0 < t) (tall : t < T) (qp : 0 < q) :
    ∃ j : Fin 27, c.Avoids t (c.C.candidate q T (Fin.castLE (by decide) j)) := by
  by_contra bad
  have choose (j : Fin 27) : ∃ i, (c.panelPlane t i).atPt (c.C.candidate q T (Fin.castLE (by decide) j)) = 0 := by
    by_contra! e
    exact bad ⟨j,e⟩
  choose f blocked using choose
  have inj : Function.Injective f := by
    intro j k e
    have a := blocked j
    rw [e] at a
    have u := c.plane_diff t T (c.C.tipDrift q (Fin.castLE (by decide) j)*T) (c.C.tipDrift q (Fin.castLE (by decide) k)*T) (f k)
    unfold Chart.candidate at a
    have b := blocked k
    unfold Chart.candidate at b
    rw [a,b,sub_self] at u
    have y := sub_eq_zero.mp ((mul_eq_zero.mp u.symm).resolve_left
      (sub_ne_zero.mpr (c.horizontal tp (f k)).symm))
    have drift := mul_right_cancel₀ (tp.trans tall).ne' y
    unfold Chart.tipDrift at drift
    have eq := (div_left_inj₀ (show 200*q ≠ 0 by positivity)).mp (add_left_cancel drift)
    exact Fin.ext (Nat.cast_injective eq : (Fin.castLE (by decide : 27 ≤ 29) j).val = (Fin.castLE (by decide : 27 ≤ 29) k).val)
  have no := Fintype.card_le_of_injective f inj
  simp [Index] at no


theorem tips (ok : c.C.Valid q) (tp : 0 < t) (tall : t < T) :
    ∃ j : Fin 29, let W := c.C.candidate q T j
      t < c.level.atPt W ∧ c.Avoids t W ∧ Branches.Tall c.C.O W T ∧
      ∀ i, Across (c.lateral t i) (c.crown t W i) := by
  obtain ⟨j,avoid⟩ := c.grid_avoids tp tall (by linarith only [ok.many] : 0 < q)
  refine ⟨Fin.castLE (by decide) j,?_,avoid,ok.tall (tp.trans tall) _,fun i => c.ledge_seam tp avoid i⟩
  simpa only [level,Chart.candidate_level] using tall

end VertexDecision.DiskSection.ShortBand.Profile
