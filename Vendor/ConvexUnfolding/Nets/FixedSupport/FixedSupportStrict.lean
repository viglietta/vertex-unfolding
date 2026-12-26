module

public import ConvexUnfolding.Nets.FixedSupport.CrossFacets0
public import ConvexUnfolding.Nets.FixedSupport.CrossFacets1
public import ConvexUnfolding.Nets.FixedSupport.CrossVerts
public import ConvexUnfolding.Nets.FixedSupport.CrossGaps0
public import ConvexUnfolding.Nets.FixedSupport.CrossGaps1
public import ConvexUnfolding.Nets.FixedSupport.CrossGaps2
public import ConvexUnfolding.Nets.FixedSupport.CrossGaps3
public import ConvexUnfolding.Nets.FixedSupport.IntraAll0
public import ConvexUnfolding.Nets.FixedSupport.IntraAll1
public import ConvexUnfolding.Nets.FixedSupport.IntraAll2
public import ConvexUnfolding.Nets.FixedSupport.IntraAll3
public import ConvexUnfolding.Nets.FixedSupport.IntraAll4
public import ConvexUnfolding.Nets.FixedSupport.IntraAll5
public import ConvexUnfolding.Nets.FixedSupport.IntraAll6
public import ConvexUnfolding.Nets.FixedSupport.IntraAll7
public import ConvexUnfolding.Nets.FixedSupport.IntraAll8
public import ConvexUnfolding.Nets.FixedSupport.IntraAll9
public import ConvexUnfolding.Nets.FixedSupport.IntraAll10
public import ConvexUnfolding.Nets.FixedSupport.IntraAll11
public import ConvexUnfolding.Nets.FixedSupport.ApexRows

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
Generated dispatch part by an inline script; see the design notes.

# Strict support of every inherited fixed facet, with no remaining row hypothesis

`fixed_facets_strict`: for the actual macro execution, every point of the Theorem A box and
the actual inherited fixed output `out`, every facet `out[i]` and every corner of every facet
`out[k]` whose inherited label is not a corner label of `out[i]` lies strictly on the inner side:
`signedSide (out[i].value 0) corner < 0`. Same-cell pairs come from the kernel row checks
(`IntraAll*`), cross-cell pairs from the uniform argument (`CrossCell.cross_pair` with the
`CrossFacets*`, `CrossVerts`, `CrossGaps*` certificates). Together with `apex_strict`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.CyclicHistory
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionD.SourceFanReferenceSupport

theorem vtab_length : vtab.length=901 := by decide +kernel
theorem facetCell_length : facetCell.length=1798 := by decide +kernel
theorem cellLabels_length : cellLabels.length=24 := by decide +kernel

theorem allFacetX (i : Nat) (hi : i<1798) : facetXOK vtab labels14 facetCell cellInfo i=true := by
  have hq : i/100<18 := by omega
  have h1 : 100*(i/100)≤i := Nat.mul_div_le i 100
  have h2 : i<100*(i/100)+100 := by omega
  generalize i/100 = q at hq h1 h2
  rcases q with _ | q
  · exact rangeAll_sound _ 0 100 facetx_chunk0 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 100 100 facetx_chunk1 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 200 100 facetx_chunk2 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 300 100 facetx_chunk3 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 400 100 facetx_chunk4 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 500 100 facetx_chunk5 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 600 100 facetx_chunk6 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 700 100 facetx_chunk7 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 800 100 facetx_chunk8 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 900 100 facetx_chunk9 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1000 100 facetx_chunk10 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1100 100 facetx_chunk11 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1200 100 facetx_chunk12 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1300 100 facetx_chunk13 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1400 100 facetx_chunk14 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1500 100 facetx_chunk15 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1600 100 facetx_chunk16 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1700 98 facetx_chunk17 i (by omega) (by omega)
  omega

theorem allVert (j : Nat) (hi : j<901) : vcertOK vtab vcert j=true := by
  have hq : j/50<19 := by omega
  have h1 : 50*(j/50)≤j := Nat.mul_div_le j 50
  have h2 : j<50*(j/50)+50 := by omega
  generalize j/50 = q at hq h1 h2
  rcases q with _ | q
  · exact rangeAll_sound _ 0 50 vcert_chunk0 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 50 50 vcert_chunk1 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 100 50 vcert_chunk2 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 150 50 vcert_chunk3 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 200 50 vcert_chunk4 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 250 50 vcert_chunk5 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 300 50 vcert_chunk6 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 350 50 vcert_chunk7 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 400 50 vcert_chunk8 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 450 50 vcert_chunk9 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 500 50 vcert_chunk10 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 550 50 vcert_chunk11 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 600 50 vcert_chunk12 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 650 50 vcert_chunk13 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 700 50 vcert_chunk14 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 750 50 vcert_chunk15 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 800 50 vcert_chunk16 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 850 50 vcert_chunk17 j (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 900 1 vcert_chunk18 j (by omega) (by omega)
  omega

theorem allIntra (i : Nat) (hi : i<1798) : intraOK glob vtab labels14 facetCell cellLabels i=true := by
  have hq : i/15<120 := by omega
  have h1 : 15*(i/15)≤i := Nat.mul_div_le i 15
  have h2 : i<15*(i/15)+15 := by omega
  generalize i/15 = q at hq h1 h2
  rcases q with _ | q
  · exact rangeAll_sound _ 0 15 intra_chunk0 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 15 15 intra_chunk1 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 30 15 intra_chunk2 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 45 15 intra_chunk3 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 60 15 intra_chunk4 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 75 15 intra_chunk5 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 90 15 intra_chunk6 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 105 15 intra_chunk7 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 120 15 intra_chunk8 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 135 15 intra_chunk9 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 150 15 intra_chunk10 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 165 15 intra_chunk11 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 180 15 intra_chunk12 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 195 15 intra_chunk13 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 210 15 intra_chunk14 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 225 15 intra_chunk15 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 240 15 intra_chunk16 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 255 15 intra_chunk17 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 270 15 intra_chunk18 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 285 15 intra_chunk19 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 300 15 intra_chunk20 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 315 15 intra_chunk21 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 330 15 intra_chunk22 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 345 15 intra_chunk23 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 360 15 intra_chunk24 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 375 15 intra_chunk25 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 390 15 intra_chunk26 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 405 15 intra_chunk27 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 420 15 intra_chunk28 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 435 15 intra_chunk29 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 450 15 intra_chunk30 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 465 15 intra_chunk31 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 480 15 intra_chunk32 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 495 15 intra_chunk33 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 510 15 intra_chunk34 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 525 15 intra_chunk35 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 540 15 intra_chunk36 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 555 15 intra_chunk37 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 570 15 intra_chunk38 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 585 15 intra_chunk39 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 600 15 intra_chunk40 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 615 15 intra_chunk41 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 630 15 intra_chunk42 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 645 15 intra_chunk43 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 660 15 intra_chunk44 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 675 15 intra_chunk45 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 690 15 intra_chunk46 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 705 15 intra_chunk47 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 720 15 intra_chunk48 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 735 15 intra_chunk49 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 750 15 intra_chunk50 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 765 15 intra_chunk51 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 780 15 intra_chunk52 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 795 15 intra_chunk53 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 810 15 intra_chunk54 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 825 15 intra_chunk55 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 840 15 intra_chunk56 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 855 15 intra_chunk57 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 870 15 intra_chunk58 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 885 15 intra_chunk59 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 900 15 intra_chunk60 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 915 15 intra_chunk61 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 930 15 intra_chunk62 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 945 15 intra_chunk63 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 960 15 intra_chunk64 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 975 15 intra_chunk65 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 990 15 intra_chunk66 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1005 15 intra_chunk67 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1020 15 intra_chunk68 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1035 15 intra_chunk69 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1050 15 intra_chunk70 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1065 15 intra_chunk71 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1080 15 intra_chunk72 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1095 15 intra_chunk73 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1110 15 intra_chunk74 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1125 15 intra_chunk75 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1140 15 intra_chunk76 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1155 15 intra_chunk77 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1170 15 intra_chunk78 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1185 15 intra_chunk79 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1200 15 intra_chunk80 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1215 15 intra_chunk81 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1230 15 intra_chunk82 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1245 15 intra_chunk83 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1260 15 intra_chunk84 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1275 15 intra_chunk85 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1290 15 intra_chunk86 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1305 15 intra_chunk87 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1320 15 intra_chunk88 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1335 15 intra_chunk89 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1350 15 intra_chunk90 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1365 15 intra_chunk91 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1380 15 intra_chunk92 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1395 15 intra_chunk93 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1410 15 intra_chunk94 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1425 15 intra_chunk95 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1440 15 intra_chunk96 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1455 15 intra_chunk97 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1470 15 intra_chunk98 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1485 15 intra_chunk99 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1500 15 intra_chunk100 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1515 15 intra_chunk101 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1530 15 intra_chunk102 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1545 15 intra_chunk103 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1560 15 intra_chunk104 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1575 15 intra_chunk105 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1590 15 intra_chunk106 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1605 15 intra_chunk107 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1620 15 intra_chunk108 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1635 15 intra_chunk109 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1650 15 intra_chunk110 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1665 15 intra_chunk111 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1680 15 intra_chunk112 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1695 15 intra_chunk113 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1710 15 intra_chunk114 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1725 15 intra_chunk115 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1740 15 intra_chunk116 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1755 15 intra_chunk117 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1770 15 intra_chunk118 i (by omega) (by omega)
  rcases q with _ | q
  · exact rangeAll_sound _ 1785 13 intra_chunk119 i (by omega) (by omega)
  omega

theorem allGap (C : Nat) (hC : C<24) : gapCell glob vtab cellLabels cellInfo C=true := by
  rcases C with _ | C
  · exact gap_cell0
  rcases C with _ | C
  · exact gap_cell1
  rcases C with _ | C
  · exact gap_cell2
  rcases C with _ | C
  · exact gap_cell3
  rcases C with _ | C
  · exact gap_cell4
  rcases C with _ | C
  · exact gap_cell5
  rcases C with _ | C
  · exact gap_cell6
  rcases C with _ | C
  · exact gap_cell7
  rcases C with _ | C
  · exact gap_cell8
  rcases C with _ | C
  · exact gap_cell9
  rcases C with _ | C
  · exact gap_cell10
  rcases C with _ | C
  · exact gap_cell11
  rcases C with _ | C
  · exact gap_cell12
  rcases C with _ | C
  · exact gap_cell13
  rcases C with _ | C
  · exact gap_cell14
  rcases C with _ | C
  · exact gap_cell15
  rcases C with _ | C
  · exact gap_cell16
  rcases C with _ | C
  · exact gap_cell17
  rcases C with _ | C
  · exact gap_cell18
  rcases C with _ | C
  · exact gap_cell19
  rcases C with _ | C
  · exact gap_cell20
  rcases C with _ | C
  · exact gap_cell21
  rcases C with _ | C
  · exact gap_cell22
  rcases C with _ | C
  · exact gap_cell23
  omega

/-- Strict support of every inherited fixed facet against every corner not labelled on it,
for every point of the Theorem A box (no row hypothesis remains). -/
theorem fixed_facets_strict (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (T t0 t1 t2 eps xi : Rat) (hT : 1≤T)
    (h0lo : (glob.f0n:Rat)/glob.f0d/T≤t0) (h0hi : t0<1/2)
    (h1lo : (glob.f1n:Rat)/glob.f1d/T≤t1) (h1hi : t1<1/2)
    (h2lo : (glob.f2n:Rat)/glob.f2d/T≤t2) (h2hi : t2<1/2)
    (heps0 : 0≤eps) (heps1 : eps≤1/power 260) (hxi0 : 0≤xi) (hxi1 : xi≤1) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env)
      (fixedActions (boxRelief (1/T) t0 t1 t2 eps xi))=some out)
    (i k : Nat) (f g : EFacet) (hf : out[i]?=some f) (hg : out[k]?=some g)
    (t u : Labels) (ht : labels14[i]?=some t) (hu : labels14[k]?=some u) :
    ((u.1≠t.1 ∧ u.1≠t.2.1 ∧ u.1≠t.2.2) → signedSide (f.value 0) (g.value 0).p0<0) ∧
    ((u.2.1≠t.1 ∧ u.2.1≠t.2.1 ∧ u.2.1≠t.2.2) → signedSide (f.value 0) (g.value 0).p1<0) ∧
    ((u.2.2≠t.1 ∧ u.2.2≠t.2.1 ∧ u.2.2≠t.2.2) → signedSide (f.value 0) (g.value 0).p2<0) := by
  apply fixed_support_of_rows env hrun T t0 t1 t2 eps xi hT h0lo h0hi h1lo h1hi h2lo h2hi heps0 heps1
    hxi0 hxi1 out hh i k f g hf hg t u ht hu
  intro va vb vc vj j ha hb hc hj h1 h2 h3
  have hi : i<1798 := by
    have := (List.getElem?_eq_some_iff.mp ht).1
    rwa [final_face_count] at this
  have hjl : j<901 := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    rwa [vtab_length] at this
  cases hC : facetCell[i]? with
  | none =>
    have : i<facetCell.length := by rw [facetCell_length]; exact hi
    rw [List.getElem?_eq_getElem this] at hC; cases hC
  | some C =>
    have hint := allIntra i hi
    cases hjs : cellLabels[C]? with
    | none =>
      unfold intraOK at hint
      simp only [ht,hC,hjs] at hint
      exact absurd hint (by decide)
    | some js =>
      by_cases hmem : j∈js
      · exact rowPos_of_check _ _ _ _
          (intraOK_sound glob vtab labels14 facetCell cellLabels i hint t C js ht hC hjs
            va vb vc vj j ha hb hc hmem hj h1 h2 h3)
      · have hC24 : C<24 := by
          have := (List.getElem?_eq_some_iff.mp hjs).1
          rwa [cellLabels_length] at this
        obtain ⟨f0,f0d,f1,f1d,f2,f2d⟩ := glob_f
        exact cross_pair glob glob_dx glob_dh glob_dD glob_M_rat f0 f0d f1 f1d f2 f2d
          vtab labels14 facetCell cellLabels cellInfo vcert i C t js ht hC hjs
          (allFacetX i hi) (allGap C hC24) va vb vc vj j ha hb hc hj (allVert j hjl) hmem

end ConvexUnfolding.SectionH.FixedSupport.Cert
