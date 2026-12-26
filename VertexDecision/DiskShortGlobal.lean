import VertexDecision.DiskShortMetricClear
import VertexDecision.DiskShortMap

noncomputable section
namespace VertexDecision.DiskSection.ShortBand
open Flare Flare.Sections Separation DiskArms

variable {k q t s : ℝ} {c : Chart} {W : V3}

def Candidate (c : Chart) (q : ℝ) (W : V3) := ∃ T, 0 < T ∧ ∃ j, W = c.candidate q T j

theorem Candidate.rays (h : Candidate c q W) (tp : 0 < t) (ok : c.Valid q) :
    ∀ x ∈ c.points t W, x ∈ c.rim ∨ ∃ r v : V3, ∃ u : ℝ,
      r ∈ c.rim ∧ x = r + u • v ∧ 0 < u ∧ Speed c.M v ∧
      4*q*|v.2.1-c.drift*v.2.2| ≤ v.2.2 := by
  rintro _ ⟨i|(_|i),rfl⟩
  · exact .inl ⟨i,rfl⟩
  · obtain ⟨T,hi,j,rfl⟩ := h
    exact .inr ⟨c.O,velocity c.g 0 (c.tipDrift q j),T,⟨0,by simp [Chart.anchor,Chart.world]⟩,
      c.candidate_ray q T j,hi,ok.tip_rate j,ok.tip_interval j⟩
  · exact .inr ⟨c.foot i,c.rate i,t,⟨_,(c.foot_eq i).symm⟩,rfl,tp,ok.speed i,ok.interval i⟩

theorem Candidate.bounded (h : Candidate c q W) (tp : 0 < t) (ok : c.Valid q)
    {S : Set V3} (sub : S ⊆ c.points t W) : BoundedLift c.M c.rim S := by
  intro x hx
  rcases h.rays tp ok x (sub hx) with a|⟨r,v,u,hr,e,up,spd,_⟩
  · exact .inl a
  · exact .inr ⟨r,v,u,.vertex hr,e,up,spd.lift c.big⟩

theorem Candidate.upper_bound (a : Candidate c q W) (tp : 0 < t) (ok : c.Valid q)
    (l : 120*c.M*q*|k| ≤ 1) (high : c.drift+1/(3*q) ≤ s) (x : V3)
    (h : x ∈ c.points t W) :
    ∃ i, (divider k s).atPt x ≤ (divider k s).atPt (c.anchor i) := by
  rcases a.rays tp ok x h with ⟨i,rfl⟩|⟨_,v,d,⟨i,rfl⟩,rfl,u,w,e⟩
  · exact ⟨i,le_rfl⟩
  have z := (abs_le.mp (speed_incline l ok.many w e)).2
  refine ⟨i,?_⟩
  rw [divider_eval]
  apply add_le_of_nonpos_right
  exact mul_nonpos_of_nonneg_of_nonpos u.le (by
    linarith only [z,mul_le_mul_of_nonneg_right high (w.lift c.big).1.le])

theorem Candidate.lower_bound (a : Candidate c q W) (tp : 0 < t) (ok : c.Valid q)
    (l : 120*c.M*q*|k| ≤ 1) (low : s ≤ c.drift-1/(3*q)) (x : V3)
    (h : x ∈ c.points t W) :
    ∃ i, (divider k s).atPt (c.anchor i) ≤ (divider k s).atPt x := by
  rcases a.rays tp ok x h with ⟨i,rfl⟩|⟨_,v,d,⟨i,rfl⟩,rfl,u,w,e⟩
  · exact ⟨i,le_rfl⟩
  have z := (abs_le.mp (speed_incline l ok.many w e)).1
  refine ⟨i,?_⟩
  rw [divider_eval]
  apply le_add_of_nonneg_right
  exact mul_nonneg u.le (by
    linarith only [z,mul_le_mul_of_nonneg_right low (w.lift c.big).1.le])

theorem Profile.subset (P : Profile) (t : ℝ) (W : V3) (f : Panel) :
    {x | P.face t W f.1 f.2 x} ⊆ P.C.points t W := by
  rcases f with ⟨_|_,i⟩
  · rintro _ (rfl|rfl|rfl|rfl)
    · exact ⟨DiskMap.base _,(P.foot_eq i).symm⟩
    · exact ⟨DiskMap.base _,(P.foot_eq (next i)).symm⟩
    · exact ⟨DiskMap.band (P.idx i),rfl⟩
    exact ⟨DiskMap.band (P.idx (next i)),rfl⟩
  rintro _ (rfl|rfl|rfl)
  · exact ⟨DiskMap.band (P.idx i),rfl⟩
  · exact ⟨DiskMap.band (P.idx (next i)),rfl⟩
  exact ⟨DiskMap.tip,rfl⟩

variable {F D : Type}

def profile (b : Batch D) (g : D → Fin 3) (d : D) : Profile := ⟨b.chart d,g d⟩

def faces (b : Batch D) (g : D → Fin 3) (W : D → V3) (walls : F → V3 → Prop) :
    F ⊕ D × Panel → V3 → Prop
  | .inl f => walls f
  | .inr (d,p) => (profile b g d).face (b.t d) (W d) p.1 p.2

structure Global (M q : ℝ) (walls : F → V3 → Prop) (rim : D → Fin 3 → V3)
    (rank : D → ℝ) (b : Batch D) (g : D → Fin 3) (W : D → V3) : Prop where
  valid : b.Valid M q walls rim rank
  works : ∀ d, (profile b g d).Works (b.t d) (W d)
  close : ∀ d, (profile b g d).Close (b.t d)
  tip : ∀ d, ∃ j : Fin 29, W d = (b.chart d).candidate q (1000*M*b.t d) j

variable {M B : ℝ} {walls : F → V3 → Prop} {rim : D → Fin 3 → V3}
    {rank : D → ℝ} {b : Batch D}

theorem build (h : b.Valid M q walls rim rank) (frame : Frames walls rim)
    (bp : 0 < B) (small : ∀ f x y, walls f x → walls f y → sq3 (x-y) ≤ B^2)
    (far : ∀ d, 2*M*B ≤ b.t d) (g : D → Fin 3) :
    ∃ W, Global M q walls rim rank b g W := by
  have near (d) : (profile b g d).Close (b.t d) :=
    Profile.close_of_batch h frame bp small d (far d) _
  have hit (d) : ∃ j : Fin 29,
      (profile b g d).Works (b.t d) ((b.chart d).candidate q (1000*M*b.t d) j) := by
    rw [← (h.ready d).scale]
    exact (near d).assemble (h.ready d).valid (h.positive d)
  choose j works using hit
  exact ⟨_,h,works,near,fun d => ⟨j d,rfl⟩⟩

end VertexDecision.DiskSection.ShortBand
