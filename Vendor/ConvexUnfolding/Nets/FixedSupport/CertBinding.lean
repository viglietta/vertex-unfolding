module

public import ConvexUnfolding.Nets.FixedSupport.RowCertificate
public import ConvexUnfolding.Polyhedron.Source.SourceComparisonPyramid
public import ConvexUnfolding.Polyhedron.Source.SourceComparisonTransfer

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Binding the certificate table to the Lean symbolic geometry, by labels

The vertex table is indexed by the inherited vertex labels `0 … 900`. Instead of
replaying the 887 births in the kernel (which exhausted memory in a measured
attempt: the list edits are not shared), the binding is local:

* `macroOK`: the 24 macro facets of `macroForm` (relief-free data from the
  inherited checked jet trace) have corners related to the table records of
  their inherited labels `macroLabels`;
* `birthsOK`: for every birth `k` of the inherited `plan`, the table record of
  the new label is exactly the barycentric combination (inherited
  coefficients) of the records of the address's parent labels, plus the unit
  height increment of `ReliefBox` (`dh`-scaled), and the profile bound is
  propagated (`Σ b_i DM_i + dD · pertUnit 1 k ≤ DM_new`).

`formRun_rel` proves, by simulating the symbolic replay alongside the inherited
label replay `plan_label_replay`, that for every `0 ≤ ξ ≤ 1` the output of
`formRun ξ` is facetwise related to `labels14` (the inherited final labels):
each corner has footprint and relief-free height form equal to its label's
record (after scaling) and profile value `0 ≤ d ≤ DM/dD`.
`apexMatches` checks the comparison-apex record against the apex.
-/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.CyclicHistory (Turn)
open ConvexUnfolding.RationalArea

/-! ### Pointwise list relation -/

def Rel2 {α β : Type} (P : α → β → Prop) : List α → List β → Prop
  | [],[] => True
  | a::as,b::bs => P a b ∧ Rel2 P as bs
  | _,_ => False

section Rel2
variable {α β : Type} (P : α → β → Prop)

theorem rel2_take : ∀ (as : List α) (bs : List β) (n : Nat), Rel2 P as bs →
    Rel2 P (as.take n) (bs.take n)
  | [],[],_,_ => by simp [Rel2]
  | _::_,_::_,0,_ => by simp [Rel2]
  | _::as,_::bs,n+1,h => ⟨h.1,rel2_take as bs n h.2⟩
  | [],_::_,_,h => by simp [Rel2] at h
  | _::_,[],_,h => by simp [Rel2] at h

theorem rel2_drop : ∀ (as : List α) (bs : List β) (n : Nat), Rel2 P as bs →
    Rel2 P (as.drop n) (bs.drop n)
  | [],[],_,_ => by simp [Rel2]
  | _::_,_::_,0,h => h
  | _::as,_::bs,n+1,h => rel2_drop as bs n h.2
  | [],_::_,_,h => by simp [Rel2] at h
  | _::_,[],_,h => by simp [Rel2] at h

theorem rel2_append : ∀ (as : List α) (bs : List β) (cs : List α) (ds : List β),
    Rel2 P as bs → Rel2 P cs ds → Rel2 P (as++cs) (bs++ds)
  | [],[],_,_,_,h => h
  | _::as,_::bs,cs,ds,h,h' => ⟨h.1,rel2_append as bs cs ds h.2 h'⟩
  | [],_::_,_,_,h,_ => by simp [Rel2] at h
  | _::_,[],_,_,h,_ => by simp [Rel2] at h

theorem rel2_get : ∀ (as : List α) (bs : List β) (i : Nat) (b : β), Rel2 P as bs →
    bs[i]?=some b → ∃ a, as[i]?=some a ∧ P a b
  | [],[],_,_,_,hb => by simp at hb
  | a::_,_::_,0,b,h,hb => by
    simp only [List.getElem?_cons_zero,Option.some.injEq] at hb
    subst hb; exact ⟨a,rfl,h.1⟩
  | _::as,_::bs,i+1,b,h,hb => by
    simp only [List.getElem?_cons_succ] at hb ⊢
    exact rel2_get as bs i b h.2 hb
  | [],_::_,_,_,h,_ => by simp [Rel2] at h
  | _::_,[],_,_,h,_ => by simp [Rel2] at h

theorem rel2_get_left : ∀ (as : List α) (bs : List β) (i : Nat) (a : α), Rel2 P as bs →
    as[i]?=some a → ∃ b, bs[i]?=some b ∧ P a b
  | [],[],_,_,_,ha => by simp at ha
  | _::_,b::_,0,a,h,ha => by
    simp only [List.getElem?_cons_zero,Option.some.injEq] at ha
    subst ha; exact ⟨b,rfl,h.1⟩
  | _::as,_::bs,i+1,a,h,ha => by
    simp only [List.getElem?_cons_succ] at ha ⊢
    exact rel2_get_left as bs i a h.2 ha
  | [],_::_,_,_,h,_ => by simp [Rel2] at h
  | _::_,[],_,_,h,_ => by simp [Rel2] at h

end Rel2

/-! ### Corner and facet relations -/

/-- A symbolic corner (at any `ξ`) matches a table record. -/
def CornerRel (G : CGlob) (p : RPt HForm) (v : VRec) : Prop :=
  p.x*G.dx=(v.x.val:Rat) ∧ p.y*G.dx=(v.y.val:Rat) ∧ p.z.h0*G.dh=(v.h0.val:Rat) ∧
  p.z.g*G.dh=(v.g.val:Rat) ∧ p.z.b0*G.dh=(v.b0.val:Rat) ∧ p.z.b1*G.dh=(v.b1.val:Rat) ∧
  p.z.b2*G.dh=(v.b2.val:Rat) ∧ 0≤p.z.d ∧ p.z.d*G.dD≤(v.dm:Rat)

def cornerOK (G : CGlob) (p : RPt HForm) (v : VRec) : Bool :=
  decide (p.x*G.dx=(v.x.val:Rat)) && decide (p.y*G.dx=(v.y.val:Rat)) &&
  decide (p.z.h0*G.dh=(v.h0.val:Rat)) && decide (p.z.g*G.dh=(v.g.val:Rat)) &&
  decide (p.z.b0*G.dh=(v.b0.val:Rat)) && decide (p.z.b1*G.dh=(v.b1.val:Rat)) &&
  decide (p.z.b2*G.dh=(v.b2.val:Rat)) && decide (0≤p.z.d) && decide (p.z.d*G.dD≤(v.dm:Rat))

theorem cornerOK_sound (G : CGlob) (p : RPt HForm) (v : VRec) (h : cornerOK G p v=true) :
    CornerRel G p v := by
  simp only [cornerOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩

/-- A symbolic facet matches the records of a label triple. -/
def FacetRel (G : CGlob) (vt : List VRec) (f : RFacet HForm) (t : Labels) : Prop :=
  ∃ va vb vc, vt[t.1]?=some va ∧ vt[t.2.1]?=some vb ∧ vt[t.2.2]?=some vc ∧
    CornerRel G f.p0 va ∧ CornerRel G f.p1 vb ∧ CornerRel G f.p2 vc

def facetMatch (G : CGlob) (vt : List VRec) (f : RFacet HForm) (t : Labels) : Bool :=
  match vt[t.1]?,vt[t.2.1]?,vt[t.2.2]? with
  | some va,some vb,some vc => cornerOK G f.p0 va && cornerOK G f.p1 vb && cornerOK G f.p2 vc
  | _,_,_ => false

theorem facetMatch_sound (G : CGlob) (vt : List VRec) (f : RFacet HForm) (t : Labels)
    (h : facetMatch G vt f t=true) : FacetRel G vt f t := by
  unfold facetMatch at h
  cases ha : vt[t.1]? with
  | none => rw [ha] at h; simp at h
  | some va =>
    cases hb : vt[t.2.1]? with
    | none => rw [ha,hb] at h; simp at h
    | some vb =>
      cases hc : vt[t.2.2]? with
      | none => rw [ha,hb,hc] at h; simp at h
      | some vc =>
        rw [ha,hb,hc] at h
        simp only [Bool.and_eq_true] at h
        exact ⟨va,vb,vc,ha,hb,hc,cornerOK_sound G _ _ h.1.1,cornerOK_sound G _ _ h.1.2,
          cornerOK_sound G _ _ h.2⟩

def listMatch (G : CGlob) (vt : List VRec) : List (RFacet HForm) → List Labels → Bool
  | [],[] => true
  | f::fs,t::ts => facetMatch G vt f t && listMatch G vt fs ts
  | _,_ => false

theorem listMatch_sound (G : CGlob) (vt : List VRec) :
    ∀ (fs : List (RFacet HForm)) (ts : List Labels), listMatch G vt fs ts=true →
      Rel2 (FacetRel G vt) fs ts
  | [],[],_ => trivial
  | f::fs,t::ts,h => by
    simp only [listMatch,Bool.and_eq_true] at h
    exact ⟨facetMatch_sound G vt f t h.1,listMatch_sound G vt fs ts h.2⟩
  | [],_::_,h => by simp [listMatch] at h
  | _::_,[],h => by simp [listMatch] at h

/-- The macro facets match their inherited labels. -/
def macroOK (G : CGlob) (vt : List VRec) : Bool := listMatch G vt macroForm macroLabels

/-! ### Local birth checks -/

def apexRecOK (G : CGlob) (c : HistoryPlan.Coefficients) (k : Nat) (va vb vc vn : VRec) : Bool :=
  decide (c.b0*(va.x.val:Rat)+c.b1*(vb.x.val:Rat)+c.b2*(vc.x.val:Rat)=(vn.x.val:Rat)) &&
  decide (c.b0*(va.y.val:Rat)+c.b1*(vb.y.val:Rat)+c.b2*(vc.y.val:Rat)=(vn.y.val:Rat)) &&
  decide (c.b0*(va.h0.val:Rat)+c.b1*(vb.h0.val:Rat)+c.b2*(vc.h0.val:Rat)=(vn.h0.val:Rat)) &&
  decide (c.b0*(va.g.val:Rat)+c.b1*(vb.g.val:Rat)+c.b2*(vc.g.val:Rat)+
    (G.dh:Rat)*guardUnit k=(vn.g.val:Rat)) &&
  decide (c.b0*(va.b0.val:Rat)+c.b1*(vb.b0.val:Rat)+c.b2*(vc.b0.val:Rat)+
    (G.dh:Rat)*baseUnit 0 k=(vn.b0.val:Rat)) &&
  decide (c.b0*(va.b1.val:Rat)+c.b1*(vb.b1.val:Rat)+c.b2*(vc.b1.val:Rat)+
    (G.dh:Rat)*baseUnit 1 k=(vn.b1.val:Rat)) &&
  decide (c.b0*(va.b2.val:Rat)+c.b1*(vb.b2.val:Rat)+c.b2*(vc.b2.val:Rat)+
    (G.dh:Rat)*baseUnit 2 k=(vn.b2.val:Rat)) &&
  decide (c.b0*(va.dm:Rat)+c.b1*(vb.dm:Rat)+c.b2*(vc.dm:Rat)+(G.dD:Rat)*pertUnit 1 k≤(vn.dm:Rat))

def birthOK (G : CGlob) (vt : List VRec) (k : Nat) (rc : Recipe) : Bool :=
  match vt[rc.address.parent.1]?,vt[rc.address.parent.2.1]?,vt[rc.address.parent.2.2]?,
    vt[rc.address.vertex]? with
  | some va,some vb,some vc,some vn =>
    apexRecOK G (coefficientAt coefficients rc.coefficient rc.swap) k va vb vc vn
  | _,_,_,_ => false

def birthsOK (G : CGlob) (vt : List VRec) : Nat → List Recipe → Bool
  | _,[] => true
  | k,rc::rcs => birthOK G vt k rc && birthsOK G vt (k+1) rcs

theorem birthsOK_append (G : CGlob) (vt : List VRec) :
    ∀ (k : Nat) (as bs : List Recipe), birthsOK G vt k as=true → birthsOK G vt (k+as.length) bs=true →
      birthsOK G vt k (as++bs)=true
  | k,[],bs,_,h => by simpa using h
  | k,a::as,bs,h1,h2 => by
    simp only [birthsOK,Bool.and_eq_true,List.cons_append] at h1 ⊢
    refine ⟨h1.1,birthsOK_append G vt (k+1) as bs h1.2 ?_⟩
    simp only [List.length_cons] at h2
    rw [show k+1+as.length=k+(as.length+1) by omega]; exact h2

/-- Chunked form: a check of the first `c` recipes and of the rest. -/
theorem birthsOK_take_drop (G : CGlob) (vt : List VRec) (k c : Nat) (rs : List Recipe)
    (hc : c≤rs.length) (h1 : birthsOK G vt k (rs.take c)=true)
    (h2 : birthsOK G vt (k+c) (rs.drop c)=true) : birthsOK G vt k rs=true := by
  have h := birthsOK_append G vt k (rs.take c) (rs.drop c) h1
    (by rw [List.length_take,Nat.min_eq_left hc]; exact h2)
  rwa [List.take_append_drop] at h

theorem apex_rel (G : CGlob) (c : HistoryPlan.Coefficients) (hc : c.Positive) (k : Nat) (xi : Rat)
    (hxi0 : 0≤xi) (hxi1 : xi≤1) (f : RFacet HForm) (va vb vc vn : VRec)
    (ra : CornerRel G f.p0 va) (rb : CornerRel G f.p1 vb) (rc : CornerRel G f.p2 vc)
    (h : apexRecOK G c k va vb vc vn=true) (idx : Nat) (t : Turn) :
    CornerRel G (rapex formAp f ⟨idx,t,c.b0,c.b1,c.b2,unitForm xi k⟩) vn := by
  simp only [apexRecOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hx,hy⟩,hh0⟩,hg⟩,hb0⟩,hb1⟩,hb2⟩,hdm⟩ := h
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := ra
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := rb
  obtain ⟨c1,c2,c3,c4,c5,c6,c7,c8,c9⟩ := rc
  obtain ⟨p0,p1,p2,_⟩ := hc
  have hu := pertUnit_bounds xi hxi0 hxi1 k
  simp only [rapex,formAp,unitForm]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← hx,← a1,← b1,← c1]; grind
  · rw [← hy,← a2,← b2,← c2]; grind
  · rw [← hh0,← a3,← b3,← c3]; grind
  · rw [← hg,← a4,← b4,← c4]; grind
  · rw [← hb0,← a5,← b5,← c5]; grind
  · rw [← hb1,← a6,← b6,← c6]; grind
  · rw [← hb2,← a7,← b7,← c7]; grind
  · have := Rat.mul_nonneg (Rat.le_of_lt p0) a8
    have := Rat.mul_nonneg (Rat.le_of_lt p1) b8
    have := Rat.mul_nonneg (Rat.le_of_lt p2) c8
    grind
  · have m0 := Rat.mul_le_mul_of_nonneg_left a9 (Rat.le_of_lt p0)
    have m1 := Rat.mul_le_mul_of_nonneg_left b9 (Rat.le_of_lt p1)
    have m2 := Rat.mul_le_mul_of_nonneg_left c9 (Rat.le_of_lt p2)
    have hD : (0:Rat)≤(G.dD:Rat) := by exact_mod_cast Nat.zero_le _
    have m3 := Rat.mul_le_mul_of_nonneg_left hu.2 hD
    grind

theorem rotate_rel (G : CGlob) (vt : List VRec) (f : RFacet HForm) (t : Labels) (r : Turn)
    (h : FacetRel G vt f t) : FacetRel G vt (rrotate r f) (rotateLabels r t) := by
  obtain ⟨va,vb,vc,ha,hb,hc,ra,rb,rc⟩ := h
  cases r
  · exact ⟨va,vb,vc,ha,hb,hc,ra,rb,rc⟩
  · exact ⟨vb,vc,va,hb,hc,ha,rb,rc,ra⟩
  · exact ⟨vc,va,vb,hc,ha,hb,rc,ra,rb⟩

/-- Simulation of the symbolic replay alongside the inherited label replay. -/
theorem replay_rel (G : CGlob) (vt : List VRec) (xi : Rat) (hxi0 : 0≤xi) (hxi1 : xi≤1) :
    ∀ (rs : List Recipe) (k : Nat) (fs : List (RFacet HForm)) (ls lsOut : List Labels),
      birthsOK G vt k rs=true → Rel2 (FacetRel G vt) fs ls →
      labelRun ls (rs.map Recipe.address)=some lsOut →
      ∃ out, rhist formAp fs (planItemsFrom (unitForm xi) k rs)=some out ∧
        Rel2 (FacetRel G vt) out lsOut := by
  intro rs
  induction rs with
  | nil =>
    intro k fs ls lsOut _ hrel hl
    cases Option.some.inj hl
    exact ⟨fs,rfl,hrel⟩
  | cons rc rcs ih =>
    intro k fs ls lsOut hb hrel hl
    simp only [birthsOK,Bool.and_eq_true] at hb
    obtain ⟨hb1,hbs⟩ := hb
    simp only [List.map_cons,labelRun] at hl
    obtain ⟨ls1,hstep,hrest⟩ := Option.bind_eq_some_iff.mp hl
    unfold labelStep at hstep
    obtain ⟨t,ht,hstep⟩ := Option.bind_eq_some_iff.mp hstep
    split at hstep
    next hrot =>
      cases Option.some.inj hstep
      obtain ⟨f,hf,hft⟩ := rel2_get (FacetRel G vt) fs ls _ t hrel ht
      have hrf := rotate_rel G vt f t rc.address.turn hft
      rw [hrot] at hrf
      obtain ⟨va,vb,vc,ha,hb',hc,ra,rb,rcc⟩ := hrf
      unfold birthOK at hb1
      rw [ha,hb',hc] at hb1
      cases hn : vt[rc.address.vertex]? with
      | none => rw [hn] at hb1; simp at hb1
      | some vn =>
        rw [hn] at hb1
        have hpos := coefficientAt_positive coefficients coefficients_positive rc.coefficient rc.swap
        let it : RItem HForm := ⟨rc.address.facetIndex,rc.address.turn,
          (coefficientAt coefficients rc.coefficient rc.swap).b0,
          (coefficientAt coefficients rc.coefficient rc.swap).b1,
          (coefficientAt coefficients rc.coefficient rc.swap).b2,unitForm xi k⟩
        have hv := apex_rel G _ hpos k xi hxi0 hxi1 (rrotate rc.address.turn f) va vb vc vn ra rb rcc
          hb1 rc.address.facetIndex rc.address.turn
        let mid := fs.take rc.address.facetIndex ++ rsplit formAp (rrotate rc.address.turn f) it ++
          fs.drop (rc.address.facetIndex+1)
        have hmid : rstep formAp fs it=some mid := by
          rw [rstep_eq]
          show (fs[rc.address.facetIndex]?).map _=_
          rw [hf]; rfl
        have hrelmid : Rel2 (FacetRel G vt) mid
            (ls.take rc.address.facetIndex ++ children rc.address.parent rc.address.vertex ++
              ls.drop (rc.address.facetIndex+1)) := by
          apply rel2_append
          · apply rel2_append
            · exact rel2_take _ fs ls _ hrel
            · exact ⟨⟨vb,vc,vn,hb',hc,hn,rb,rcc,hv⟩,⟨vc,va,vn,hc,ha,hn,rcc,ra,hv⟩,
                ⟨va,vb,vn,ha,hb',hn,ra,rb,hv⟩,trivial⟩
          · exact rel2_drop _ fs ls _ hrel
        obtain ⟨out,ho,hro⟩ := ih (k+1) mid _ lsOut hbs hrelmid hrest
        refine ⟨out,?_,hro⟩
        simp only [planItemsFrom]
        rw [rhist_cons,hmid]
        exact ho
    next => simp at hstep

/-- The symbolic replay at every `ξ ∈ [0,1]` matches the table by labels. -/
theorem formRun_rel (G : CGlob) (vt : List VRec) (hm : macroOK G vt=true)
    (hb : birthsOK G vt 0 plan=true) (xi : Rat) (hxi0 : 0≤xi) (hxi1 : xi≤1) :
    ∃ out, formRun xi=some out ∧ Rel2 (FacetRel G vt) out labels14 :=
  replay_rel G vt xi hxi0 hxi1 plan 0 macroForm macroLabels labels14 hb
    (listMatch_sound G vt macroForm macroLabels hm) plan_label_replay

/-- A related corner denotes exactly the record's point, with admissible profile. -/
theorem corner_point (G : CGlob) (hdx : 0<G.dx) (hdh : 0<G.dh) (p : RPt HForm) (v : VRec)
    (hrel : CornerRel G p v) (t3 t0 t1 t2 eps : Rat) :
    p.map (HForm.eval t3 t0 t1 t2 eps)=v.pt G t3 t0 t1 t2 eps p.z.d ∧ DOk G v p.z.d := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hrel
  have hdx0 : (0:Rat)<G.dx := by exact_mod_cast hdx
  have hdh0 : (0:Rat)<G.dh := by exact_mod_cast hdh
  have hdx' : (G.dx:Rat)≠0 := Rat.ne_of_gt hdx0
  have hdh' : (G.dh:Rat)≠0 := Rat.ne_of_gt hdh0
  refine ⟨?_,h8,h9⟩
  unfold RPt.map VRec.pt HForm.eval
  rw [← h1,← h2,← h3,← h4,← h5,← h6,← h7]
  congr 1
  · grind
  · grind
  · grind

def apexMatches (G : CGlob) (A : VRec) : Bool :=
  decide ((1/2:Rat)*G.dx=(A.x.val:Rat)) &&
  decide (ConvexUnfolding.SectionC.SourcePlacement.centerY*G.dx=(A.y.val:Rat)) &&
  decide (ConvexUnfolding.SectionE.SourceComparisonBounds.comparisonHeight*G.dh=(A.h0.val:Rat)) &&
  decide (A.g.val=0) && decide (A.b0.val=0) && decide (A.b1.val=0) && decide (A.b2.val=0)

theorem apexMatches_sound (G : CGlob) (hdx : 0<G.dx) (hdh : 0<G.dh) (A : VRec)
    (h : apexMatches G A=true) (t3 t0 t1 t2 eps : Rat) :
    A.pt G t3 t0 t1 t2 eps 0=⟨(ConvexUnfolding.SectionE.SourceComparisonPyramid.apex).x,
      (ConvexUnfolding.SectionE.SourceComparisonPyramid.apex).y,
      (ConvexUnfolding.SectionE.SourceComparisonPyramid.apex).z⟩ := by
  simp only [apexMatches,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := h
  have hdx0 : (0:Rat)<G.dx := by exact_mod_cast hdx
  have hdh0 : (0:Rat)<G.dh := by exact_mod_cast hdh
  have hdx' : (G.dx:Rat)≠0 := Rat.ne_of_gt hdx0
  have hdh' : (G.dh:Rat)≠0 := Rat.ne_of_gt hdh0
  unfold VRec.pt
  rw [h4,h5,h6,h7,← h1,← h2,← h3]
  simp only [ConvexUnfolding.SectionE.SourceComparisonPyramid.apex]
  congr 1
  · grind
  · grind
  · push_cast; grind

end ConvexUnfolding.SectionH.FixedSupport
