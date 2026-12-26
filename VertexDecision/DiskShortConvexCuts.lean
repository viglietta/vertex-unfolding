import VertexDecision.DiskShortCoord

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile
open Flare Flare.Sections
open Chart (Cut combineForm combine_eval)

variable (c : Profile) {t : ℝ} {W : V3}

theorem rate_change (i : Index) : (c.rate (next i)).1 ≠ (c.rate i).1 := by
  have mp : 0 < c.C.M := by linarith only [c.C.big]
  change c.C.sign*c.C.vx (c.idx (next i)) ≠ c.C.sign*c.C.vx (c.idx i)
  rcases c.alternating i with ⟨l,r⟩|⟨r,l⟩
  · exact (show c.C.sign*c.C.vx (c.idx i) < c.C.sign*c.C.vx (c.idx (next i)) by
      linarith only [l,r,mp]).ne'
  · exact (show c.C.sign*c.C.vx (c.idx (next i)) < c.C.sign*c.C.vx (c.idx i) by
      linarith only [l,r,mp]).ne

theorem rim_edge (tp : 0 < t) (i : Index) :
    Cut (c.lateral t i) (c.foot i) (c.foot (next i)) := by
  refine ⟨c.level,c.level_foot i,c.level_foot _,?_⟩
  rintro x (rfl|rfl|rfl|rfl) ne nt
  · exact (ne rfl).elim
  · exact (nt rfl).elim
  · rwa [c.level_point]
  · rwa [c.level_point]

theorem upper_edge (tp : 0 < t) (i : Index) :
    Cut (c.lateral t i) (c.point t i) (c.point t (next i)) := by
  refine ⟨c.C.ceiling t,by rw [c.C.ceiling_at,level_point,sub_self],
    by rw [c.C.ceiling_at,level_point,sub_self],?_⟩
  rintro x (rfl|rfl|rfl|rfl) ne nt
  · rwa [c.C.ceiling_at,level_foot,sub_zero]
  · rwa [c.C.ceiling_at,level_foot,sub_zero]
  · exact (ne rfl).elim
  · exact (nt rfl).elim

theorem crown_edge (high : t < c.level.atPt W) (i : Index) :
    Cut (c.crown t W i) (c.point t i) (c.point t (next i)) := by
  let l : Form := ⟨c.level.a,c.level.b,c.level.c,c.level.d-t⟩
  have eval (x : V3) : l.atPt x = c.level.atPt x-t := by simp [l,Form.atPt]; ring
  refine ⟨l,by rw [eval,level_point,sub_self],by rw [eval,level_point,sub_self],?_⟩
  rintro x (rfl|rfl|rfl) ne nt
  · exact (ne rfl).elim
  · exact (nt rfl).elim
  · rw [eval]; exact sub_pos.mpr high

private theorem crown_spoke {s : V3 → Prop} {i j : Index} (high : t < c.level.atPt W)
    (ne : (c.point t i).1 ≠ (c.point t j).1)
    (sub : ∀ x, s x → x = c.point t i ∨ x = c.point t j ∨ x = W) :
    Cut s W (c.point t i) := by
  let u := (c.point t j).1-(c.point t i).1
  let l : Form := ⟨u,0,0,-u*(c.point t i).1⟩
  refine ⟨c.C.tiltForm l t W,c.C.tilt_at _ _ _ high.ne,?_,?_⟩
  · rw [c.C.tilt_level _ _ _ _ (c.level_point _ _)]
    simp [l,Form.atPt]
  · intro x hx ow atI
    rcases sub x hx with rfl|rfl|rfl
    · exact (atI rfl).elim
    · rw [c.C.tilt_level _ _ _ _ (c.level_point _ _)]
      have p : 0 < u^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ne.symm)
      simp only [l,Form.atPt,u] at p ⊢
      linarith only [p]
    · exact (ow rfl).elim

theorem first_peak (tp : 0 < t) (high : t < c.level.atPt W) (i : Index) :
    Cut (c.crown t W i) W (c.point t i) :=
  c.crown_spoke high (c.horizontal tp i) fun _ h => h

theorem second_peak (tp : 0 < t) (high : t < c.level.atPt W) (i : Index) :
    Cut (c.crown t W i) W (c.point t (next i)) := by
  apply c.crown_spoke high (c.horizontal tp i).symm
  rintro x (rfl|rfl|rfl)
  · exact .inr (.inl rfl)
  · exact .inl rfl
  · exact .inr (.inr rfl)

private theorem spoke {s : V3 → Prop} {i j : Index} {g : ℝ} (tp : 0 < t)
    (rate : (c.rate j).1 ≠ (c.rate i).1) (gp : 0 ≤ g)
    (parallel : c.foot j-c.foot i = g • (c.rate j-c.rate i))
    (sub : ∀ x, s x → x = c.foot i ∨ x = c.foot j ∨ x = c.point t i ∨ x = c.point t j) :
    Cut s (c.foot i) (c.point t i) := by
  let u := (c.rate j).1-(c.rate i).1
  have pos : 0 < u^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr rate)
  let l := combineForm ⟨u,0,0,-u*(c.foot i).1⟩ c.level (-u*(c.rate i).1) 0
  have eval (x : V3) : l.atPt x =
      u*(x.1-(c.foot i).1-c.level.atPt x*(c.rate i).1) := by
    rw [show l = combineForm _ _ _ _ from rfl,combine_eval]
    simp [Form.atPt]; ring
  have bx : (c.foot j).1-(c.foot i).1 = g*u := congrArg Prod.fst parallel
  refine ⟨l,?_,?_,?_⟩
  · rw [eval,level_foot]
    ring
  · rw [eval,level_point]
    simp [point,Chart.point,foot]
  · intro x hx ne nt
    rcases sub x hx with rfl|rfl|rfl|rfl
    · exact (ne rfl).elim
    · have gt : 0 < g := by
        rcases gp.eq_or_lt with z|gt
        · rw [← z,zero_smul] at parallel
          exact (ne (sub_eq_zero.mp parallel)).elim
        exact gt
      rw [eval,level_foot,bx]
      linarith only [mul_pos gt pos]
    · exact (nt rfl).elim
    · rw [eval,level_point]
      have e : (c.point t j).1-(c.foot i).1-t*(c.rate i).1 = (g+t)*u := by
        simp only [point,Chart.point,foot,Prod.fst_add,Prod.smul_fst,smul_eq_mul,u] at bx ⊢
        linarith only [bx]
      rw [e]
      linarith only [mul_pos (add_pos_of_nonneg_of_pos gp tp) pos]

theorem first_spoke (tp : 0 < t) (i : Index) :
    Cut (c.lateral t i) (c.foot i) (c.point t i) :=
  c.spoke tp (c.rate_change i) (c.gap_nonnegative i) (c.foot_gap i) fun _ h => h

theorem second_spoke (tp : 0 < t) (i : Index) :
    Cut (c.lateral t i) (c.foot (next i)) (c.point t (next i)) := by
  apply c.spoke tp (c.rate_change i).symm (c.gap_nonnegative i)
  · rw [← neg_sub (c.foot (next i)),c.foot_gap,← neg_sub (c.rate (next i)),smul_neg]
    rfl
  rintro x (rfl|rfl|rfl|rfl)
  · exact .inr (.inl rfl)
  · exact .inl rfl
  · exact .inr (.inr (.inr rfl))
  · exact .inr (.inr (.inl rfl))

end VertexDecision.DiskSection.ShortBand.Profile
