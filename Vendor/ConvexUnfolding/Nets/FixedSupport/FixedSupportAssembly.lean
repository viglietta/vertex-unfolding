module

public import ConvexUnfolding.Nets.FixedSupport.CertTable

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Support rows of the actual inherited fixed geometry

`fixed_support_of_rows` is the binding theorem of goal (b): for the actual macro
execution, EVERY box relief `boxRelief (1/T) t0 t1 t2 ε ξ` (Theorem A box), the
actual inherited fixed output `out` of `CyclicHistory.history`, and facets
`out[i]`, `out[k]` with inherited labels `labels14[i] = t`, `labels14[k] = u`:
if the certificate rows of facet `t` against the table records of the corner
labels of `u` are positive in the sense of `RowPos` (uniformly over the box and
every admissible active-guard profile), then the inherited functional
`signedSide (out[i].value 0)` is strictly negative at every corner of `out[k]`
whose label is not a corner label of `t`.

`RowPos` is discharged per row by the kernel checker (`rowPos_of_check`, from
`RowCertificate.rowCheck_sound`) and per facet range by `rows_of_range`. The
apex version `apex_support_of_row` covers the comparison apex.

-/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.CyclicHistory
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionC.StellarOrientation
open ConvexUnfolding.SectionD.SourceFanReferenceSupport
open ConvexUnfolding.RationalArea
open Cert

/-- Uniform positivity of one certificate row over the Theorem A box. -/
def RowPos (G : CGlob) (a b c v : VRec) : Prop :=
  ∀ T t0 t1 t2 eps : Rat, 1≤T →
    (G.f0n:Rat)/G.f0d/T≤t0 → t0<1/2 → (G.f1n:Rat)/G.f1d/T≤t1 → t1<1/2 →
    (G.f2n:Rat)/G.f2d/T≤t2 → t2<1/2 → 0≤eps → eps≤1/power 260 →
    ∀ da db dc dv, DOk G a da → DOk G b db → DOk G c dc → DOk G v dv →
      0<rowValue ⟨a.pt G (1/T) t0 t1 t2 eps da,b.pt G (1/T) t0 t1 t2 eps db,
        c.pt G (1/T) t0 t1 t2 eps dc⟩ (v.pt G (1/T) t0 t1 t2 eps dv).x
        (v.pt G (1/T) t0 t1 t2 eps dv).y (v.pt G (1/T) t0 t1 t2 eps dv).z

theorem glob_dx : 0<glob.dx := by decide +kernel
theorem glob_dh : 0<glob.dh := by decide +kernel
theorem glob_dD : 0<glob.dD := by decide +kernel
theorem glob_f : 0<glob.f0n ∧ 0<glob.f0d ∧ 0<glob.f1n ∧ 0<glob.f1d ∧ 0<glob.f2n ∧ 0<glob.f2d := by
  decide +kernel

theorem glob_M_rat : (glob.M:Rat)=power 259*power 768*glob.dD := by
  have h : ((glob.M:Int):Rat)=((ConvexUnfolding.SectionG.RowChecker.pertThreshold*glob.dD:Int):Rat) :=
    congrArg (fun z : Int => (z:Rat)) glob_M
  push_cast at h
  rw [ConvexUnfolding.SectionG.RowChecker.pertThreshold_rat] at h
  exact h

/-- A kernel-accepted row is uniformly positive. -/
theorem rowPos_of_check (a b c v : VRec) (h : rowCheck glob (mkPre a b c) v=true) :
    RowPos glob a b c v := by
  intro T t0 t1 t2 eps hT h0 h0' h1 h1' h2 h2' he he' da db dc dv hda hdb hdc hdv
  obtain ⟨f0,f0d,f1,f1d,f2,f2d⟩ := glob_f
  exact rowCheck_sound glob glob_dx glob_dh glob_dD glob_M_rat f0 f0d f1 f1d f2 f2d a b c v h
    T t0 t1 t2 eps hT h0 h0' h1 h1' h2 h2' he he' da db dc dv hda hdb hdc hdv

/-- Rows of an accepted range of the facet table. -/
theorem rows_of_range (lo len : Nat) (h : checkRange glob vtab labels14 lo len=true)
    (i : Nat) (hi1 : lo≤i) (hi2 : i<lo+len) (t : Labels) (ht : labels14[i]?=some t) :
    ∀ va vb vc vj j, vtab[t.1]?=some va → vtab[t.2.1]?=some vb → vtab[t.2.2]?=some vc →
      vtab[j]?=some vj → j≠t.1 → j≠t.2.1 → j≠t.2.2 → RowPos glob va vb vc vj := by
  intro va vb vc vj j ha hb hc hj h1 h2 h3
  obtain ⟨a,b,c,ha',hb',hc',hall⟩ := checkRange_sound glob vtab labels14 lo len h i hi1 hi2 t ht
  rw [ha] at ha'; rw [hb] at hb'; rw [hc] at hc'
  cases Option.some.inj ha'; cases Option.some.inj hb'; cases Option.some.inj hc'
  exact rowPos_of_check _ _ _ _ (hall j vj hj h1 h2 h3)

/-- The facets and reference corners of the actual output, in table terms. -/
theorem actual_facet_table (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (T t0 t1 t2 eps xi : Rat) (hxi0 : 0≤xi) (hxi1 : xi≤1) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env)
      (fixedActions (boxRelief (1/T) t0 t1 t2 eps xi))=some out)
    (i : Nat) (f : EFacet) (hf : out[i]?=some f) :
    Oriented f ∧ ∃ t va vb vc da db dc, labels14[i]?=some t ∧
      vtab[t.1]?=some va ∧ vtab[t.2.1]?=some vb ∧ vtab[t.2.2]?=some vc ∧
      DOk glob va da ∧ DOk glob vb db ∧ DOk glob vc dc ∧
      refFacet f=⟨va.pt glob (1/T) t0 t1 t2 eps da,vb.pt glob (1/T) t0 t1 t2 eps db,
        vc.pt glob (1/T) t0 t1 t2 eps dc⟩ := by
  obtain ⟨_,hor⟩ := macro_reference env hrun
  have horient := history_oriented (MacroCircuitLift.facets env) _ out hor
    (fixed_actions_positive _) hh
  refine ⟨horient f (List.mem_of_getElem? hf),?_⟩
  obtain ⟨outx,_,hx,_,heq,_,_⟩ := height_decomposition env hrun (1/T) t0 t1 t2 eps xi hxi0 hxi1 out hh
  obtain ⟨out',hx',hrel⟩ := formRun_rel glob vtab macro_ok births_ok xi hxi0 hxi1
  rw [hx] at hx'
  cases Option.some.inj hx'
  have hfm : (out.map refFacet)[i]?=some (refFacet f) := by rw [List.getElem?_map,hf]; rfl
  rw [heq,List.getElem?_map] at hfm
  cases hfx : outx[i]? with
  | none => rw [hfx] at hfm; simp at hfm
  | some fx =>
    rw [hfx] at hfm
    have hfe : fx.map (HForm.eval (1/T) t0 t1 t2 eps)=refFacet f := Option.some.inj hfm
    obtain ⟨t,ht,hft⟩ := rel2_get_left (FacetRel glob vtab) outx labels14 i fx hrel hfx
    obtain ⟨va,vb,vc,ha,hb,hc,ra,rb,rc⟩ := hft
    obtain ⟨ea,da⟩ := corner_point glob glob_dx glob_dh fx.p0 va ra (1/T) t0 t1 t2 eps
    obtain ⟨eb,db⟩ := corner_point glob glob_dx glob_dh fx.p1 vb rb (1/T) t0 t1 t2 eps
    obtain ⟨ec,dc⟩ := corner_point glob glob_dx glob_dh fx.p2 vc rc (1/T) t0 t1 t2 eps
    refine ⟨t,va,vb,vc,_,_,_,ht,ha,hb,hc,da,db,dc,?_⟩
    rw [← hfe]
    show RFacet.mk (fx.p0.map _) (fx.p1.map _) (fx.p2.map _)=_
    rw [ea,eb,ec]

/-- Goal (b): certificate rows positive ⟹ the inherited support functional is
strictly negative at every corner of another facet not labelled on the facet. -/
theorem fixed_support_of_rows (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (T t0 t1 t2 eps xi : Rat) (hT : 1≤T)
    (h0lo : (glob.f0n:Rat)/glob.f0d/T≤t0) (h0hi : t0<1/2)
    (h1lo : (glob.f1n:Rat)/glob.f1d/T≤t1) (h1hi : t1<1/2)
    (h2lo : (glob.f2n:Rat)/glob.f2d/T≤t2) (h2hi : t2<1/2)
    (heps0 : 0≤eps) (heps1 : eps≤1/power 260) (hxi0 : 0≤xi) (hxi1 : xi≤1) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env)
      (fixedActions (boxRelief (1/T) t0 t1 t2 eps xi))=some out)
    (i k : Nat) (f g : EFacet) (hf : out[i]?=some f) (hg : out[k]?=some g)
    (t u : Labels) (ht : labels14[i]?=some t) (hu : labels14[k]?=some u)
    (hrows : ∀ va vb vc vj j, vtab[t.1]?=some va → vtab[t.2.1]?=some vb →
      vtab[t.2.2]?=some vc → vtab[j]?=some vj → j≠t.1 → j≠t.2.1 → j≠t.2.2 →
      RowPos glob va vb vc vj) :
    ((u.1≠t.1 ∧ u.1≠t.2.1 ∧ u.1≠t.2.2) → signedSide (f.value 0) (g.value 0).p0<0) ∧
    ((u.2.1≠t.1 ∧ u.2.1≠t.2.1 ∧ u.2.1≠t.2.2) → signedSide (f.value 0) (g.value 0).p1<0) ∧
    ((u.2.2≠t.1 ∧ u.2.2≠t.2.1 ∧ u.2.2≠t.2.2) → signedSide (f.value 0) (g.value 0).p2<0) := by
  obtain ⟨hof,t',va,vb,vc,da,db,dc,ht',ha,hb,hc,hda,hdb,hdc,hfe⟩ :=
    actual_facet_table env hrun T t0 t1 t2 eps xi hxi0 hxi1 out hh i f hf
  rw [ht] at ht'; cases Option.some.inj ht'
  obtain ⟨_,u',wa,wb,wc,ea,eb,ec,hu',hwa,hwb,hwc,hea,heb,hec,hge⟩ :=
    actual_facet_table env hrun T t0 t1 t2 eps xi hxi0 hxi1 out hh k g hg
  rw [hu] at hu'; cases Option.some.inj hu'
  have hvc := value_corners g
  have key : ∀ (j : Nat) (vj : VRec) (dj : Rat), vtab[j]?=some vj → DOk glob vj dj →
      (j≠t.1 ∧ j≠t.2.1 ∧ j≠t.2.2) →
      signedSide (f.value 0) ⟨(vj.pt glob (1/T) t0 t1 t2 eps dj).x,
        (vj.pt glob (1/T) t0 t1 t2 eps dj).y,(vj.pt glob (1/T) t0 t1 t2 eps dj).z⟩<0 := by
    intro j vj dj hj hdj hne
    rw [signed_row_neg f hof]
    rw [hfe]
    exact hrows va vb vc vj j ha hb hc hj hne.1 hne.2.1 hne.2.2 T t0 t1 t2 eps hT h0lo h0hi
      h1lo h1hi h2lo h2hi heps0 heps1 da db dc dj hda hdb hdc hdj
  have hp0 : (refFacet g).p0=wa.pt glob (1/T) t0 t1 t2 eps ea := by rw [hge]
  have hp1 : (refFacet g).p1=wb.pt glob (1/T) t0 t1 t2 eps eb := by rw [hge]
  have hp2 : (refFacet g).p2=wc.pt glob (1/T) t0 t1 t2 eps ec := by rw [hge]
  refine ⟨fun hne => ?_,fun hne => ?_,fun hne => ?_⟩
  · rw [hvc.1,hp0]; exact key _ wa ea hwa hea hne
  · rw [hvc.2.1,hp1]; exact key _ wb eb hwb heb hne
  · rw [hvc.2.2,hp2]; exact key _ wc ec hwc hec hne

/-- The comparison apex against an accepted facet. -/
theorem apex_support_of_row (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (T t0 t1 t2 eps xi : Rat) (hT : 1≤T)
    (h0lo : (glob.f0n:Rat)/glob.f0d/T≤t0) (h0hi : t0<1/2)
    (h1lo : (glob.f1n:Rat)/glob.f1d/T≤t1) (h1hi : t1<1/2)
    (h2lo : (glob.f2n:Rat)/glob.f2d/T≤t2) (h2hi : t2<1/2)
    (heps0 : 0≤eps) (heps1 : eps≤1/power 260) (hxi0 : 0≤xi) (hxi1 : xi≤1) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env)
      (fixedActions (boxRelief (1/T) t0 t1 t2 eps xi))=some out)
    (i : Nat) (f : EFacet) (hf : out[i]?=some f) (t : Labels) (ht : labels14[i]?=some t)
    (hok : apexOK glob vtab apexRec t=true) :
    signedSide (f.value 0) ConvexUnfolding.SectionE.SourceComparisonPyramid.apex<0 := by
  obtain ⟨hof,t',va,vb,vc,da,db,dc,ht',ha,hb,hc,hda,hdb,hdc,hfe⟩ :=
    actual_facet_table env hrun T t0 t1 t2 eps xi hxi0 hxi1 out hh i f hf
  rw [ht] at ht'; cases Option.some.inj ht'
  unfold apexOK at hok
  rw [ha,hb,hc] at hok
  have hA := apexMatches_sound glob glob_dx glob_dh apexRec apex_ok (1/T) t0 t1 t2 eps
  have hdA : DOk glob apexRec 0 := ⟨Rat.le_refl,by
    have : (0:Rat)≤(apexRec.dm:Rat) := by exact_mod_cast Nat.zero_le _
    grind⟩
  have hpos := rowPos_of_check va vb vc apexRec hok T t0 t1 t2 eps hT h0lo h0hi h1lo h1hi
    h2lo h2hi heps0 heps1 da db dc 0 hda hdb hdc hdA
  have e : ConvexUnfolding.SectionE.SourceComparisonPyramid.apex=
      ⟨(apexRec.pt glob (1/T) t0 t1 t2 eps 0).x,(apexRec.pt glob (1/T) t0 t1 t2 eps 0).y,
        (apexRec.pt glob (1/T) t0 t1 t2 eps 0).z⟩ := by rw [hA]
  rw [e,signed_row_neg f hof,hfe]
  exact hpos

end ConvexUnfolding.SectionH.FixedSupport
