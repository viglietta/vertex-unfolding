import VertexDecision.DiskShortMetric

noncomputable section
namespace VertexDecision.DiskSection.ShortBand.Profile
open Flare Flare.Sections
open Chart (blend)

variable (c : Profile)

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
      exact ⟨le_rfl,tp.le,0,le_rfl,by simpa using c.gap_nonnegative i,by simp [point,Chart.point]⟩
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
      · simp [point,Chart.point]
        ring
      apply Prod.ext <;> simp [point,Chart.point] <;> ring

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
      (c.C.rim_common (anchor' i) (anchor' j) (c.at_rim tp a z.symm) (c.at_rim tp b z.symm))
  rcases c.proper_section xp eq (c.section_of_hull tp a xp) (c.section_of_hull tp b xp)
      with ⟨rfl,u⟩|⟨rfl,u⟩
  · rw [u]
    exact c.C.on_ray (i := c.idx _) tp ⟨.inr (.inl rfl),.inl rfl⟩
      ⟨.inr (.inr (.inr rfl)),.inr (.inr (.inl rfl))⟩ xp.le high
  · rw [u]
    exact c.C.on_ray (i := c.idx _) tp ⟨.inl rfl,.inr (.inl rfl)⟩
      ⟨.inr (.inr (.inl rfl)),.inr (.inr (.inr rfl))⟩ xp.le high


variable {W : V3}

def crown (t : ℝ) (W : V3) (i : Index) (y : V3) :=
  y = c.point t i ∨ y = c.point t (next i) ∨ y = W

def face (t : ℝ) (W : V3) (b : Bool) (i : Index) (y : V3) :=
  if b then c.crown t W i y else c.lateral t i y

theorem seg_level (h : c.segmentAt t i x) : c.level.atPt x = t := by
  obtain ⟨r,s,_,_,eq,rfl⟩ := h
  rw [show r = 1-s by linarith only [eq],affine,c.level_point,c.level_point]
  ring

theorem crown_weights (h : Hull (c.crown t W i) x) :
    ∃ a b d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ a+b+d = 1 ∧
      x = a • c.point t i+b • c.point t (next i)+d • W := by
  induction h with
  | vertex v =>
    rcases v with rfl|rfl|rfl
    · exact ⟨1,0,0,by norm_num,le_rfl,le_rfl,by simp,by simp⟩
    · exact ⟨0,1,0,le_rfl,by norm_num,le_rfl,by simp,by simp⟩
    · exact ⟨0,0,1,le_rfl,le_rfl,by norm_num,by simp,by simp⟩
  | between s sp sl _ _ v w =>
    obtain ⟨a,b,d,ap,bp,dp,eq,rfl⟩ := v
    obtain ⟨e,f,g,ep,fp,gp,et,rfl⟩ := w
    have r := (sub_pos.mpr sl).le
    refine ⟨(1-s)*a+s*e,(1-s)*b+s*f,(1-s)*d+s*g,
      add_nonneg (mul_nonneg r ap) (mul_nonneg sp.le ep),
      add_nonneg (mul_nonneg r bp) (mul_nonneg sp.le fp),
      add_nonneg (mul_nonneg r dp) (mul_nonneg sp.le gp),?_,?_⟩
    · linear_combination (1-s)*eq+s*et
    · simp only [add_smul,smul_add,mul_smul]
      abel

theorem crown_slice (h : Hull (c.crown t W i) x) :
    ∃ z r u, c.segmentAt t i z ∧ 0 ≤ r ∧ 0 ≤ u ∧ r+u = 1 ∧ x = r • z+u • W ∧
      c.level.atPt x = t + u*(c.level.atPt W-t) := by
  obtain ⟨a,b,u,ap,bp,up,eq,rfl⟩ := c.crown_weights h
  have level : c.level.atPt (a • c.point t i+b • c.point t (next i)+u • W) =
      t + u*(c.level.atPt W-t) := by
    rw [show u = 1-a-b by linarith only [eq]]
    have f := c.level_point i t
    have g := c.level_point (next i) t
    simp only [Form.atPt,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at f g ⊢
    linear_combination a*f+b*g
  rcases (add_nonneg ap bp).eq_or_lt with k|k
  · refine ⟨c.point t i,a+b,u,⟨1,0,by norm_num,le_rfl,by simp,by simp⟩,
      k.le,up,eq,?_,level⟩
    simp [show a = 0 by linarith only [k,ap,bp],show b = 0 by linarith only [k,ap,bp]]
  · refine ⟨_,a+b,u,⟨a/(a+b),b/(a+b),div_nonneg ap k.le,div_nonneg bp k.le,
      by rw [← add_div,div_self k.ne'],rfl⟩,k.le,up,eq,?_,level⟩
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ k.ne',mul_div_cancel₀ _ k.ne']

theorem proper_mixed (tp : 0 < t) (high : t < c.level.atPt W)
    (a : Hull (c.lateral t i) x) (b : Hull (c.crown t W j) x) :
    Hull (fun y => c.lateral t i y ∧ c.crown t W j y) x := by
  obtain ⟨z,r,u,seg,rp,up,eq,mix,level⟩ := c.crown_slice b
  have u0 : u = 0 := by
    have ub := (c.coordinates tp a).2.1
    apply le_antisymm _ up
    apply nonpos_of_mul_nonpos_left _ (sub_pos.mpr high)
    linarith only [ub,level]
  rw [u0,show r = 1 by linarith only [u0,eq],zero_smul,one_smul,add_zero] at mix
  subst z
  by_cases e : i = j
  · subst j
    obtain ⟨s,v,sp,vp,tot,rfl⟩ := seg
    exact blend ⟨.inr (.inr (.inl rfl)),.inl rfl⟩
      ⟨.inr (.inr (.inr rfl)),.inr (.inl rfl)⟩ sp vp tot
  have p := c.seg_level seg
  have left := c.section_of_hull tp a (p.symm ▸ tp)
  rw [p] at left
  rcases c.proper_section tp e left seg with ⟨rfl,h⟩|⟨rfl,h⟩
  · rw [h]
    exact .vertex ⟨.inr (.inr (.inr rfl)),.inl rfl⟩
  · rw [h]
    exact .vertex ⟨.inr (.inr (.inl rfl)),.inr (.inl rfl)⟩

theorem proper_crowns (tp : 0 < t) (high : t < c.level.atPt W)
    (a : Hull (c.crown t W i) x) (b : Hull (c.crown t W j) x) :
    Hull (fun y => c.crown t W i y ∧ c.crown t W j y) x := by
  by_cases e : i = j
  · subst j
    exact Hull.mono (fun _ h => ⟨h,h⟩) a
  obtain ⟨z,r,u,seg,rp,up,eq,mix,level⟩ := c.crown_slice a
  obtain ⟨z',r',u',seg',_,_,eq',mix',level'⟩ := c.crown_slice b
  have ueq := mul_right_cancel₀ (sub_pos.mpr high).ne'
    (add_left_cancel (level.symm.trans level'))
  have req : r' = r := by linarith only [eq,eq',ueq]
  subst r' u'
  rcases rp.eq_or_lt with r0|pos
  · rw [mix,← r0,show u = 1 by linarith only [eq,r0],zero_smul,one_smul,zero_add]
    exact .vertex ⟨.inr (.inr rfl),.inr (.inr rfl)⟩
  have eqz : z = z' := smul_right_injective _ pos.ne'
    (add_right_cancel (mix.symm.trans mix'))
  subst z'
  rw [mix]
  rcases c.proper_section tp e seg seg' with ⟨rfl,h⟩|⟨rfl,h⟩
  · rw [h]
    exact blend ⟨.inr (.inl rfl),.inl rfl⟩ ⟨.inr (.inr rfl),.inr (.inr rfl)⟩ rp up eq
  · rw [h]
    exact blend ⟨.inl rfl,.inr (.inl rfl)⟩ ⟨.inr (.inr rfl),.inr (.inr rfl)⟩ rp up eq

theorem proper (tp : 0 < t) (high : t < c.level.atPt W) (b d : Bool) (i j : Index) (x : V3) :
    Hull (c.face t W b i) x ∧ Hull (c.face t W d j) x ↔
      Hull (fun y => c.face t W b i y ∧ c.face t W d j y) x := by
  constructor
  · rintro ⟨a,u⟩
    cases b <;> cases d
    · exact c.proper_panels tp a u
    · exact c.proper_mixed tp high a u
    · exact Hull.mono (fun _ h => h.symm) (c.proper_mixed tp high u a)
    · exact c.proper_crowns tp high a u
  · exact fun h => ⟨Hull.mono (fun _ e => e.1) h,Hull.mono (fun _ e => e.2) h⟩


end VertexDecision.DiskSection.ShortBand.Profile
