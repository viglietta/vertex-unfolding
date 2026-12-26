import VertexDecision.DiskRays

noncomputable section
namespace VertexDecision.DiskSection.Chart
open Flare Flare.Sections

variable (c : Chart)

def anchor : Fin 3 → V3
  | 0 => c.world 0 0 0
  | 1 => c.world c.E (c.slope*c.E+c.μ*c.E) 0
  | _ => c.world (c.E+c.F) (c.slope*(c.E+c.F)) 0

theorem foot_eq (i : Index) : c.foot i = c.anchor (node i).origin := by
  unfold foot Y X Node.e Node.f Node.m
  generalize (node i).origin = j
  fin_cases j <;> simp [anchor]

def level : Form :=
  ⟨-c.g.1,-c.g.2,1,c.g.1*c.O.1+c.g.2*c.O.2.1-c.O.2.2⟩

theorem world_level (x y t : ℝ) : c.level.atPt (c.world x y t) = t := by
  simp [level,Form.atPt,world]
  ring

theorem level_point (i : Index) (t : ℝ) : c.level.atPt (c.point t i) = t := by
  simp [point,rate,DiskArms.velocity,foot,level,Form.atPt,world]
  ring

theorem level_foot (i : Index) : c.level.atPt (c.foot i) = 0 :=
  c.world_level _ _ _

theorem level_anchor (i : Fin 3) : c.level.atPt (c.anchor i) = 0 := by
  fin_cases i <;> exact c.world_level _ _ _

theorem point_zero (i : Index) : c.point 0 i = c.foot i := by simp [point]

theorem E_pos : 0 < c.E :=
  mul_pos c.positive (add_pos_of_pos_of_nonneg zero_lt_one c.ratio)

theorem interpolate (f : Fin 3 → ℝ) : ∃ l : Form, ∀ i, l.atPt (c.anchor i) = f i := by
  let u := (f 2-f 0)/(c.E+c.F)
  let v := (f 1-f 0-u*c.E)/(c.μ*c.E)
  let a := (u-v*c.slope)/c.sign
  have first : u*(c.E+c.F) = f 2-f 0 := div_mul_cancel₀ _ (add_pos c.E_pos c.positive).ne'
  have second : v*(c.μ*c.E) = f 1-f 0-u*c.E :=
    div_mul_cancel₀ _ (mul_ne_zero c.off c.E_pos.ne')
  have sx : a*c.sign = u-v*c.slope := div_mul_cancel₀ _ c.sign_ne
  refine ⟨⟨a,v,0,f 0-a*c.O.1-v*c.O.2.1⟩,?_⟩
  intro i
  fin_cases i <;> simp [anchor,Form.atPt,world]
  · linear_combination c.E*sx+second
  · linear_combination (c.E+c.F)*sx+first

theorem anchor_injective : Function.Injective c.anchor := by
  intro i j eq
  obtain ⟨l,h⟩ := c.interpolate (fun k => if k = i then 1 else 0)
  by_contra ne
  have d := (h i).symm.trans ((congrArg l.atPt eq).trans (h j))
  simp [Ne.symm ne] at d

theorem rim_common {s u : V3 → Prop} {p : V3}
    (a : ∀ x, s x → ∃ i, x = c.anchor i)
    (b : ∀ x, u x → ∃ i, x = c.anchor i)
    (hs : Hull s p) (hu : Hull u p) : Hull (fun x => s x ∧ u x) p := by
  classical
  obtain ⟨l,h⟩ := c.interpolate (fun k => if u (c.anchor k) then 0 else 1)
  apply common_hull (s := s) (t := u) _ (fun _ i j => ⟨i,j⟩) hs hu
  refine ⟨l,?_,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := a x hx
    rw [h]
    split <;> simp_all only [le_refl,implies_true,zero_le_one,one_ne_zero,true_and]
  · intro x hx
    obtain ⟨i,rfl⟩ := b x hx
    rw [h,ite_eq_left hx]

def gap (i : Index) : ℝ :=
  if i = 8 then 2*(c.E+c.F)/(3*c.M)
  else if i = 17 then c.F/(7*c.M)
  else if i = 27 then c.E/(2*c.M)
  else 0

theorem gap_nonnegative (i : Index) : 0 ≤ c.gap i := by
  have mp : 0 < c.M := by linarith only [c.big]
  have fp := c.positive
  have ep := c.E_pos
  unfold gap
  split_ifs <;> positivity

theorem same_rim : ∀ i : Index, i ≠ 8 → i ≠ 17 → i ≠ 27 →
    (node i).origin = (node (next i)).origin := by decide

private theorem planar_gap (i : Index) :
    c.X (next i)-c.X i = c.gap i*(c.vx (next i)-c.vx i) ∧
    c.Y (next i)-c.Y i = c.gap i*(c.vy (next i)-c.vy i) := by
  have mp : 0 < c.M := by linarith only [c.big]
  by_cases h : i = 8 ∨ i = 17 ∨ i = 27
  · rcases h with rfl|rfl|rfl
    all_goals
      norm_num [gap,X,Y,vx,vy,Node.e,Node.f,Node.m,E,
        show next 8 = 9 by decide,show next 17 = 18 by decide,show next 27 = 0 by decide,node]
      constructor <;> field_simp <;> ring
  · push Not at h
    have eq := same_rim i h.1 h.2.1 h.2.2
    simp [gap,h.1,h.2.1,h.2.2,X,Y,Node.e,Node.f,Node.m,eq]

def tangent (i : Index) := c.rate (next i)-c.rate i

theorem foot_gap (i : Index) :
    c.foot (next i)-c.foot i = c.gap i • c.tangent i := by
  obtain ⟨x,y⟩ := c.planar_gap i
  apply Prod.ext
  · simp [foot,world,tangent,rate,DiskArms.velocity]
    linear_combination c.sign*x
  apply Prod.ext <;> simp [foot,world,tangent,rate,DiskArms.velocity]
  · linarith only [y]
  · linear_combination c.g.1*c.sign*x+c.g.2*y

theorem point_gap (i : Index) (t : ℝ) :
    c.point t (next i) = c.point t i+(c.gap i+t) • c.tangent i := by
  unfold point
  rw [sub_eq_iff_eq_add.mp (c.foot_gap i),add_smul,tangent,smul_sub t]
  abel

def lateral (t : ℝ) (i : Index) (x : V3) :=
  x = c.foot i ∨ x = c.foot (next i) ∨ x = c.point t i ∨ x = c.point t (next i)

variable {t : ℝ} {i j : Index} {x : V3}

theorem coordinates (tp : 0 < t) (h : Hull (c.lateral t i) x) :
    0 ≤ c.level.atPt x ∧ c.level.atPt x ≤ t ∧
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ c.gap i+c.level.atPt x ∧
      x = c.point (c.level.atPt x) i + r • c.tangent i := by
  induction h with
  | vertex v =>
    rcases v with rfl|rfl|rfl|rfl
    · rw [c.level_foot]
      exact ⟨le_rfl,tp.le,0,le_rfl,by simpa using c.gap_nonnegative i,by simp [point]⟩
    · rw [c.level_foot]
      exact ⟨le_rfl,tp.le,c.gap i,c.gap_nonnegative i,by simp,by
        simpa [point_zero] using c.point_gap i 0⟩
    · rw [c.level_point]
      exact ⟨tp.le,le_rfl,0,le_rfl,add_nonneg (c.gap_nonnegative i) tp.le,by simp⟩
    · rw [c.level_point]
      exact ⟨tp.le,le_rfl,_,add_nonneg (c.gap_nonnegative i) tp.le,le_rfl,c.point_gap i t⟩
  | @between a b s lo hi _ _ u v =>
    obtain ⟨la,ha,r,rp,rr,ea⟩ := u
    obtain ⟨lb,hb,q,qp,qq,eb⟩ := v
    have w := (sub_pos.mpr hi).le
    rw [affine]
    refine ⟨add_nonneg (mul_nonneg w la) (mul_nonneg lo.le lb),?_,
      (1-s)*r+s*q,add_nonneg (mul_nonneg w rp) (mul_nonneg lo.le qp),?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_left ha w,mul_le_mul_of_nonneg_left hb lo.le]
    · linarith only [mul_le_mul_of_nonneg_left rr w,mul_le_mul_of_nonneg_left qq lo.le]
    · conv_lhs => rw [ea,eb]
      apply Prod.ext
      · simp [point]
        ring
      apply Prod.ext <;> simp [point] <;> ring

theorem section_of_hull (tp : 0 < t) (h : Hull (c.lateral t i) x)
    (xp : 0 < c.level.atPt x) : c.segmentAt (c.level.atPt x) i x := by
  obtain ⟨_,_,r,rp,rr,eq⟩ := c.coordinates tp h
  let g := c.gap i+c.level.atPt x
  have gp : 0 < g := add_pos_of_nonneg_of_pos (c.gap_nonnegative i) xp
  have le : r/g ≤ 1 := (div_le_one gp).mpr rr
  refine ⟨1-r/g,r/g,sub_nonneg.mpr le,div_nonneg rp gp.le,by ring,?_⟩
  rw [c.point_gap,smul_add,smul_smul,show r/g*(c.gap i+c.level.atPt x) = r from
    div_mul_cancel₀ r gp.ne',← add_assoc,← add_smul,sub_add_cancel,one_smul]
  exact eq

theorem on_ray {s : V3 → Prop} (tp : 0 < t)
    (base : s (c.foot i)) (far : s (c.point t i)) {u : ℝ}
    (lo : 0 ≤ u) (hi : u ≤ t) : Hull s (c.point u i) := by
  rcases lo.eq_or_lt with z|up
  · rw [← z,c.point_zero]
    exact .vertex base
  rcases hi.eq_or_lt with z|lt
  · rw [z]
    exact .vertex far
  have h := Hull.between (u/t) (div_pos up tp) ((div_lt_one tp).mpr lt)
    (Hull.vertex base) (Hull.vertex far)
  rw [point,smul_add,smul_smul,div_mul_cancel₀ u tp.ne',← add_assoc,← add_smul,
    sub_add_cancel,one_smul] at h
  exact h

theorem at_rim (tp : 0 < t) (h : Hull (c.lateral t i) x)
    (z : c.level.atPt x = 0) : Hull (fun y => y = c.foot i ∨ y = c.foot (next i)) x := by
  apply (Hull.high c.level _ h).2 z
  rintro y (rfl|rfl|rfl|rfl)
  · exact ⟨(c.level_foot _).ge,fun _ => Or.inl rfl⟩
  · exact ⟨(c.level_foot _).ge,fun _ => Or.inr rfl⟩
  · rw [c.level_point]
    exact ⟨tp.le,fun e => (tp.ne' e).elim⟩
  · rw [c.level_point]
    exact ⟨tp.le,fun e => (tp.ne' e).elim⟩

theorem proper_panels (tp : 0 < t) (a : Hull (c.lateral t i) x)
    (b : Hull (c.lateral t j) x) : Hull (fun p => c.lateral t i p ∧ c.lateral t j p) x := by
  by_cases eq : i = j
  · subst j
    exact Hull.mono (fun _ u => ⟨u,u⟩) a
  obtain ⟨low,high,_⟩ := c.coordinates tp a
  rcases low.eq_or_lt with z|xp
  · have anchor' (i : Index) (y : V3) (p : y = c.foot i ∨ y = c.foot (next i)) :
        ∃ j, y = c.anchor j := by
      rcases p with rfl|rfl <;> exact ⟨_,c.foot_eq _⟩
    exact Hull.mono (fun _ ⟨u,v⟩ => ⟨u.imp_right Or.inl,v.imp_right Or.inl⟩)
      (c.rim_common (anchor' i) (anchor' j) (c.at_rim tp a z.symm) (c.at_rim tp b z.symm))
  rcases c.proper_section xp eq (c.section_of_hull tp a xp) (c.section_of_hull tp b xp)
      with ⟨rfl,u⟩|⟨rfl,u⟩
  · rw [u]
    exact c.on_ray tp ⟨.inr (.inl rfl),.inl rfl⟩
      ⟨.inr (.inr (.inr rfl)),.inr (.inr (.inl rfl))⟩ xp.le high
  · rw [u]
    exact c.on_ray tp ⟨.inl rfl,.inr (.inl rfl)⟩
      ⟨.inr (.inr (.inl rfl)),.inr (.inr (.inr rfl))⟩ xp.le high

end VertexDecision.DiskSection.Chart
