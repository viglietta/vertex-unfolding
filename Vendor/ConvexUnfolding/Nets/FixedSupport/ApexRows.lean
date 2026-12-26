module

public import ConvexUnfolding.Nets.FixedSupport.IntraCell
public import ConvexUnfolding.Nets.FixedSupport.CrossFast

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The comparison apex against every inherited fixed facet except the source
parent facet `labels14[0] = (0,1,2)` (1797 rows, one kernel `decide`), and its
consequence for the actual geometry through `apex_support_of_row`:
`apex_strict` (strict part of interface 2 at the apex, for every box point). -/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.CyclicHistory
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionD.SourceFanReferenceSupport
open Cert

theorem apex_chunk0 : ((labels14.drop (1+100*0)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_chunk1 : ((labels14.drop (1+100*1)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_chunk2 : ((labels14.drop (1+100*2)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_chunk3 : ((labels14.drop (1+100*3)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_chunk4 : ((labels14.drop (1+100*4)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_chunk5 : ((labels14.drop (1+100*5)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_chunk6 : ((labels14.drop (1+100*6)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_chunk7 : ((labels14.drop (1+100*7)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_chunk8 : ((labels14.drop (1+100*8)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_chunk9 : ((labels14.drop (1+100*9)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_chunk10 : ((labels14.drop (1+100*10)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_chunk11 : ((labels14.drop (1+100*11)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_chunk12 : ((labels14.drop (1+100*12)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_chunk13 : ((labels14.drop (1+100*13)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_chunk14 : ((labels14.drop (1+100*14)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_chunk15 : ((labels14.drop (1+100*15)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_chunk16 : ((labels14.drop (1+100*16)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_chunk17 : ((labels14.drop (1+100*17)).take 100).all (apexOK glob vtab apexRec)=true := by
  rw [← apexOKT_eq]; decide +kernel

theorem apex_rows_ok : ∀ j, j<18 → ((labels14.drop (1+100*j)).take 100).all (apexOK glob vtab apexRec)=true := by
  intro j hj
  rcases j with _ | j
  · exact apex_chunk0
  rcases j with _ | j
  · exact apex_chunk1
  rcases j with _ | j
  · exact apex_chunk2
  rcases j with _ | j
  · exact apex_chunk3
  rcases j with _ | j
  · exact apex_chunk4
  rcases j with _ | j
  · exact apex_chunk5
  rcases j with _ | j
  · exact apex_chunk6
  rcases j with _ | j
  · exact apex_chunk7
  rcases j with _ | j
  · exact apex_chunk8
  rcases j with _ | j
  · exact apex_chunk9
  rcases j with _ | j
  · exact apex_chunk10
  rcases j with _ | j
  · exact apex_chunk11
  rcases j with _ | j
  · exact apex_chunk12
  rcases j with _ | j
  · exact apex_chunk13
  rcases j with _ | j
  · exact apex_chunk14
  rcases j with _ | j
  · exact apex_chunk15
  rcases j with _ | j
  · exact apex_chunk16
  rcases j with _ | j
  · exact apex_chunk17
  omega

theorem apex_strict (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (T t0 t1 t2 eps xi : Rat) (hT : 1≤T)
    (h0lo : (glob.f0n:Rat)/glob.f0d/T≤t0) (h0hi : t0<1/2)
    (h1lo : (glob.f1n:Rat)/glob.f1d/T≤t1) (h1hi : t1<1/2)
    (h2lo : (glob.f2n:Rat)/glob.f2d/T≤t2) (h2hi : t2<1/2)
    (heps0 : 0≤eps) (heps1 : eps≤1/power 260) (hxi0 : 0≤xi) (hxi1 : xi≤1) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env)
      (fixedActions (boxRelief (1/T) t0 t1 t2 eps xi))=some out)
    (i : Nat) (hi : 1≤i) (f : EFacet) (hf : out[i]?=some f) :
    signedSide (f.value 0) ConvexUnfolding.SectionE.SourceComparisonPyramid.apex<0 := by
  obtain ⟨_,t,_,_,_,_,_,_,ht,_⟩ := actual_facet_table env hrun T t0 t1 t2 eps xi hxi0 hxi1 out hh i f hf
  have hlen : i<1798 := by
    have := List.getElem?_eq_some_iff.mp ht
    obtain ⟨h1,_⟩ := this
    rw [final_face_count] at h1; exact h1
  have hj : (i-1)/100<18 := by omega
  have hmem : t∈(labels14.drop (1+100*((i-1)/100))).take 100 := by
    have : ((labels14.drop (1+100*((i-1)/100))).take 100)[(i-1)%100]?=some t := by
      rw [List.getElem?_take]
      simp only [Nat.mod_lt _ (show 0<100 by decide),↓reduceIte,List.getElem?_drop]
      rw [show 1+100*((i-1)/100)+(i-1)%100=i by omega]; exact ht
    exact List.mem_of_getElem? this
  exact apex_support_of_row env hrun T t0 t1 t2 eps xi hT h0lo h0hi h1lo h1hi h2lo h2hi heps0 heps1
    hxi0 hxi1 out hh i f hf t ht (List.all_eq_true.mp (apex_rows_ok _ hj) t hmem)

end ConvexUnfolding.SectionH.FixedSupport
