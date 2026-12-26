import VertexDecision.RawSupport

noncomputable section
namespace VertexDecision.Cap.Patch.Frame
open Flare Flare.Sections


variable (f : Frame) (t : Cuts) (r : Rates)

theorem probe_origin (m : Row) :
    (f.probe t r m 1).atPt (f.raw t (.inr m)) = -1 := by
  simp [probe,f.rayForm_origin]

theorem probe_raw (small : ∀ m i, 0 < r m i ∧ r m i < 1/2) (m : Row)
    (k : Knot) (ne : k ≠ .inr m) :
    1 < (f.probe t r m 1).atPt (f.raw t k) := by
  refine f.raw_support t _ m (f.probe_origin t r m) ?_ k ne
  intro i
  have eq := f.probe_at_mark t (r := r) (fun m i => (small m i).1) m i 1
  rw [tip,mul_one,mix_eval,probe_origin] at eq
  obtain ⟨p,q⟩ := small m i
  by_contra! e
  linarith only [eq,q,mul_le_mul_of_nonneg_left e p.le]

theorem half_certified (small : ∀ m i, 0 < r m i ∧ r m i < 1/2) :
    Certified (f.tip t r 1) := by
  constructor
  rintro (i|m)
  · refine ⟨_,f.fits_old t (r := r) ?_ i⟩
    intro m j
    rw [mul_one]
    exact ⟨(small m j).1,(small m j).2.trans (by norm_num)⟩
  refine ⟨f.probe t r m 1,fun x => ⟨?_,?_⟩⟩
  · rcases x with i|⟨n,j⟩
    · intro eq
      contradiction
    intro eq
    change (Sum.inr n : Knot) = .inr m at eq
    rw [Sum.inr.inj eq]
    exact f.probe_at_mark t (r := r) (fun m i => (small m i).1) m j 1
  intro ne
  have h := f.probe_raw t r small m (base x) ne
  rcases x with i|⟨n,j⟩
  · exact zero_lt_one.trans h
  change 1 < (f.probe t r m 1).atPt (f.raw t (.inr n)) at h
  have a : -1 ≤ (f.probe t r m 1).atPt (f.raw t (ray n j)) := by
    by_cases e : ray n j = .inr m
    · rw [e,f.probe_origin]
    exact le_trans (by norm_num) (f.probe_raw t r small m _ e).le
  obtain ⟨p,q⟩ := small n j
  rw [tip,mul_one,mix_eval]
  linarith only [q,mul_le_mul_of_nonneg_left a p.le,
    mul_lt_mul_of_pos_left h (show 0 < 1-r n j by linarith only [q])]

theorem certified_half (d : ℝ) (small : ∀ m i, 0 < r m i*d ∧ r m i*d < 1/2) :
    Certified (f.tip t r d) := by
  let rr : Rates := fun m i => r m i*d
  have e : f.tip t r d = f.tip t rr 1 := by
    funext x
    rcases x with i|⟨n,j⟩
    · rfl
    simp [tip,rr]
  rw [e]
  exact f.half_certified t rr small

theorem uniform_certified (d : ℝ) (small : ∀ m i, 0 < r m i*d ∧ r m i*d < 1/3) :
    Certified (f.tip t r d) :=
  f.certified_half t r d (fun m i => ⟨(small m i).1,(small m i).2.trans (by norm_num)⟩)


end VertexDecision.Cap.Patch.Frame
