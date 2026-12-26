module

public import ConvexUnfolding.Polyhedron.MacroRawBlock0
public import ConvexUnfolding.Polyhedron.MacroRawBlock1
public import ConvexUnfolding.Polyhedron.MacroRawBlock2
public import ConvexUnfolding.Polyhedron.MacroRawBlock3
public import ConvexUnfolding.Polyhedron.MacroRawBlock4
public import ConvexUnfolding.Polyhedron.MacroRawBlock5
public import ConvexUnfolding.Polyhedron.MacroRawBlock6
public import ConvexUnfolding.Polyhedron.MacroRawBlock7
public import ConvexUnfolding.Polyhedron.MacroRawBlock8
public import ConvexUnfolding.Polyhedron.MacroRawBlock9
public import ConvexUnfolding.Polyhedron.MacroRawBlock10
public import ConvexUnfolding.Polyhedron.MacroRawBlock11
public import ConvexUnfolding.Polyhedron.MacroRawBlock12
public import ConvexUnfolding.Polyhedron.MacroRawBlock13
public import ConvexUnfolding.Polyhedron.MacroRawBlock14
public import ConvexUnfolding.Polyhedron.MacroRawBlock15
public import ConvexUnfolding.Polyhedron.MacroRawBlock16
public import ConvexUnfolding.Polyhedron.MacroRawBlock17
public import ConvexUnfolding.Polyhedron.MacroRawBlock18
public import ConvexUnfolding.Polyhedron.MacroRawBlock19
public import ConvexUnfolding.Polyhedron.MacroRawBlock20
public import ConvexUnfolding.Polyhedron.MacroRawBlock21
public import ConvexUnfolding.Polyhedron.MacroRawBlock22
public import ConvexUnfolding.Polyhedron.MacroRawBlock23
public import ConvexUnfolding.Polyhedron.MacroRawBlock24
public import ConvexUnfolding.Polyhedron.MacroRawBlock25
public import ConvexUnfolding.Polyhedron.MacroRawBlock26
public import ConvexUnfolding.Polyhedron.MacroRawBlock27
public import ConvexUnfolding.Polyhedron.MacroRawBlock28
public import ConvexUnfolding.Polyhedron.MacroRawBlock29
public import ConvexUnfolding.Polyhedron.MacroRawBlock30
public import ConvexUnfolding.Polyhedron.MacroRawBlock31
public import ConvexUnfolding.Polyhedron.MacroRawBlock32
public import ConvexUnfolding.Polyhedron.MacroRawBlock33
public import ConvexUnfolding.Polyhedron.MacroRawBlock34
public import ConvexUnfolding.Polyhedron.MacroRawBlock35
public import ConvexUnfolding.Polyhedron.MacroRawBlock36
public import ConvexUnfolding.Polyhedron.MacroRawBlock37
public import ConvexUnfolding.Polyhedron.MacroRawBlock38
public import ConvexUnfolding.Polyhedron.MacroRawBlock39
public import ConvexUnfolding.Polyhedron.MacroRawBlock40
public import ConvexUnfolding.Polyhedron.MacroRawBlock41
public import ConvexUnfolding.Polyhedron.MacroRawBlock42
public import ConvexUnfolding.Polyhedron.MacroRawBlock43
public import ConvexUnfolding.Polyhedron.MacroRawBlock44
public import ConvexUnfolding.Polyhedron.MacroRawBlock45
public import ConvexUnfolding.Polyhedron.MacroRawBlock46
public import ConvexUnfolding.Polyhedron.MacroRawBlock47
public import ConvexUnfolding.Polyhedron.MacroRawBlock48
public import ConvexUnfolding.Polyhedron.MacroRawBlock49
public import ConvexUnfolding.Polyhedron.MacroRawBlock50
public import ConvexUnfolding.Polyhedron.MacroRawGeometry

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
All 51 independently kernel-checked integer blocks compose to the original
literal rational macro execution, with the original exact seed geometry. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroRawBase
open ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionC.MacroCircuitData
open ConvexUnfolding.SectionC.StellarHistoryJet
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)

theorem compose_runs (env mid out : List Jet) (p q : List Instruction)
    (hp : jetRun env p=some mid) (hq : jetRun mid q=some out) :
    jetRun env (p++q)=some out := by
  rewrite [jetRun_append,hp]
  exact hq

theorem prefix_run0 : jetRun [] programPrefix0=some tracePrefix0 := rfl

theorem prefix_run1 : jetRun [] programPrefix1=some tracePrefix1 :=
  compose_runs [] tracePrefix0 tracePrefix1 programPrefix0 programBlock0
    prefix_run0 MacroRawBlock0.block_run

theorem prefix_run2 : jetRun [] programPrefix2=some tracePrefix2 :=
  compose_runs [] tracePrefix1 tracePrefix2 programPrefix1 programBlock1
    prefix_run1 MacroRawBlock1.block_run

theorem prefix_run3 : jetRun [] programPrefix3=some tracePrefix3 :=
  compose_runs [] tracePrefix2 tracePrefix3 programPrefix2 programBlock2
    prefix_run2 MacroRawBlock2.block_run

theorem prefix_run4 : jetRun [] programPrefix4=some tracePrefix4 :=
  compose_runs [] tracePrefix3 tracePrefix4 programPrefix3 programBlock3
    prefix_run3 MacroRawBlock3.block_run

theorem prefix_run5 : jetRun [] programPrefix5=some tracePrefix5 :=
  compose_runs [] tracePrefix4 tracePrefix5 programPrefix4 programBlock4
    prefix_run4 MacroRawBlock4.block_run

theorem prefix_run6 : jetRun [] programPrefix6=some tracePrefix6 :=
  compose_runs [] tracePrefix5 tracePrefix6 programPrefix5 programBlock5
    prefix_run5 MacroRawBlock5.block_run

theorem prefix_run7 : jetRun [] programPrefix7=some tracePrefix7 :=
  compose_runs [] tracePrefix6 tracePrefix7 programPrefix6 programBlock6
    prefix_run6 MacroRawBlock6.block_run

theorem prefix_run8 : jetRun [] programPrefix8=some tracePrefix8 :=
  compose_runs [] tracePrefix7 tracePrefix8 programPrefix7 programBlock7
    prefix_run7 MacroRawBlock7.block_run

theorem prefix_run9 : jetRun [] programPrefix9=some tracePrefix9 :=
  compose_runs [] tracePrefix8 tracePrefix9 programPrefix8 programBlock8
    prefix_run8 MacroRawBlock8.block_run

theorem prefix_run10 : jetRun [] programPrefix10=some tracePrefix10 :=
  compose_runs [] tracePrefix9 tracePrefix10 programPrefix9 programBlock9
    prefix_run9 MacroRawBlock9.block_run

theorem prefix_run11 : jetRun [] programPrefix11=some tracePrefix11 :=
  compose_runs [] tracePrefix10 tracePrefix11 programPrefix10 programBlock10
    prefix_run10 MacroRawBlock10.block_run

theorem prefix_run12 : jetRun [] programPrefix12=some tracePrefix12 :=
  compose_runs [] tracePrefix11 tracePrefix12 programPrefix11 programBlock11
    prefix_run11 MacroRawBlock11.block_run

theorem prefix_run13 : jetRun [] programPrefix13=some tracePrefix13 :=
  compose_runs [] tracePrefix12 tracePrefix13 programPrefix12 programBlock12
    prefix_run12 MacroRawBlock12.block_run

theorem prefix_run14 : jetRun [] programPrefix14=some tracePrefix14 :=
  compose_runs [] tracePrefix13 tracePrefix14 programPrefix13 programBlock13
    prefix_run13 MacroRawBlock13.block_run

theorem prefix_run15 : jetRun [] programPrefix15=some tracePrefix15 :=
  compose_runs [] tracePrefix14 tracePrefix15 programPrefix14 programBlock14
    prefix_run14 MacroRawBlock14.block_run

theorem prefix_run16 : jetRun [] programPrefix16=some tracePrefix16 :=
  compose_runs [] tracePrefix15 tracePrefix16 programPrefix15 programBlock15
    prefix_run15 MacroRawBlock15.block_run

theorem prefix_run17 : jetRun [] programPrefix17=some tracePrefix17 :=
  compose_runs [] tracePrefix16 tracePrefix17 programPrefix16 programBlock16
    prefix_run16 MacroRawBlock16.block_run

theorem prefix_run18 : jetRun [] programPrefix18=some tracePrefix18 :=
  compose_runs [] tracePrefix17 tracePrefix18 programPrefix17 programBlock17
    prefix_run17 MacroRawBlock17.block_run

theorem prefix_run19 : jetRun [] programPrefix19=some tracePrefix19 :=
  compose_runs [] tracePrefix18 tracePrefix19 programPrefix18 programBlock18
    prefix_run18 MacroRawBlock18.block_run

theorem prefix_run20 : jetRun [] programPrefix20=some tracePrefix20 :=
  compose_runs [] tracePrefix19 tracePrefix20 programPrefix19 programBlock19
    prefix_run19 MacroRawBlock19.block_run

theorem prefix_run21 : jetRun [] programPrefix21=some tracePrefix21 :=
  compose_runs [] tracePrefix20 tracePrefix21 programPrefix20 programBlock20
    prefix_run20 MacroRawBlock20.block_run

theorem prefix_run22 : jetRun [] programPrefix22=some tracePrefix22 :=
  compose_runs [] tracePrefix21 tracePrefix22 programPrefix21 programBlock21
    prefix_run21 MacroRawBlock21.block_run

theorem prefix_run23 : jetRun [] programPrefix23=some tracePrefix23 :=
  compose_runs [] tracePrefix22 tracePrefix23 programPrefix22 programBlock22
    prefix_run22 MacroRawBlock22.block_run

theorem prefix_run24 : jetRun [] programPrefix24=some tracePrefix24 :=
  compose_runs [] tracePrefix23 tracePrefix24 programPrefix23 programBlock23
    prefix_run23 MacroRawBlock23.block_run

theorem prefix_run25 : jetRun [] programPrefix25=some tracePrefix25 :=
  compose_runs [] tracePrefix24 tracePrefix25 programPrefix24 programBlock24
    prefix_run24 MacroRawBlock24.block_run

theorem prefix_run26 : jetRun [] programPrefix26=some tracePrefix26 :=
  compose_runs [] tracePrefix25 tracePrefix26 programPrefix25 programBlock25
    prefix_run25 MacroRawBlock25.block_run

theorem prefix_run27 : jetRun [] programPrefix27=some tracePrefix27 :=
  compose_runs [] tracePrefix26 tracePrefix27 programPrefix26 programBlock26
    prefix_run26 MacroRawBlock26.block_run

theorem prefix_run28 : jetRun [] programPrefix28=some tracePrefix28 :=
  compose_runs [] tracePrefix27 tracePrefix28 programPrefix27 programBlock27
    prefix_run27 MacroRawBlock27.block_run

theorem prefix_run29 : jetRun [] programPrefix29=some tracePrefix29 :=
  compose_runs [] tracePrefix28 tracePrefix29 programPrefix28 programBlock28
    prefix_run28 MacroRawBlock28.block_run

theorem prefix_run30 : jetRun [] programPrefix30=some tracePrefix30 :=
  compose_runs [] tracePrefix29 tracePrefix30 programPrefix29 programBlock29
    prefix_run29 MacroRawBlock29.block_run

theorem prefix_run31 : jetRun [] programPrefix31=some tracePrefix31 :=
  compose_runs [] tracePrefix30 tracePrefix31 programPrefix30 programBlock30
    prefix_run30 MacroRawBlock30.block_run

theorem prefix_run32 : jetRun [] programPrefix32=some tracePrefix32 :=
  compose_runs [] tracePrefix31 tracePrefix32 programPrefix31 programBlock31
    prefix_run31 MacroRawBlock31.block_run

theorem prefix_run33 : jetRun [] programPrefix33=some tracePrefix33 :=
  compose_runs [] tracePrefix32 tracePrefix33 programPrefix32 programBlock32
    prefix_run32 MacroRawBlock32.block_run

theorem prefix_run34 : jetRun [] programPrefix34=some tracePrefix34 :=
  compose_runs [] tracePrefix33 tracePrefix34 programPrefix33 programBlock33
    prefix_run33 MacroRawBlock33.block_run

theorem prefix_run35 : jetRun [] programPrefix35=some tracePrefix35 :=
  compose_runs [] tracePrefix34 tracePrefix35 programPrefix34 programBlock34
    prefix_run34 MacroRawBlock34.block_run

theorem prefix_run36 : jetRun [] programPrefix36=some tracePrefix36 :=
  compose_runs [] tracePrefix35 tracePrefix36 programPrefix35 programBlock35
    prefix_run35 MacroRawBlock35.block_run

theorem prefix_run37 : jetRun [] programPrefix37=some tracePrefix37 :=
  compose_runs [] tracePrefix36 tracePrefix37 programPrefix36 programBlock36
    prefix_run36 MacroRawBlock36.block_run

theorem prefix_run38 : jetRun [] programPrefix38=some tracePrefix38 :=
  compose_runs [] tracePrefix37 tracePrefix38 programPrefix37 programBlock37
    prefix_run37 MacroRawBlock37.block_run

theorem prefix_run39 : jetRun [] programPrefix39=some tracePrefix39 :=
  compose_runs [] tracePrefix38 tracePrefix39 programPrefix38 programBlock38
    prefix_run38 MacroRawBlock38.block_run

theorem prefix_run40 : jetRun [] programPrefix40=some tracePrefix40 :=
  compose_runs [] tracePrefix39 tracePrefix40 programPrefix39 programBlock39
    prefix_run39 MacroRawBlock39.block_run

theorem prefix_run41 : jetRun [] programPrefix41=some tracePrefix41 :=
  compose_runs [] tracePrefix40 tracePrefix41 programPrefix40 programBlock40
    prefix_run40 MacroRawBlock40.block_run

theorem prefix_run42 : jetRun [] programPrefix42=some tracePrefix42 :=
  compose_runs [] tracePrefix41 tracePrefix42 programPrefix41 programBlock41
    prefix_run41 MacroRawBlock41.block_run

theorem prefix_run43 : jetRun [] programPrefix43=some tracePrefix43 :=
  compose_runs [] tracePrefix42 tracePrefix43 programPrefix42 programBlock42
    prefix_run42 MacroRawBlock42.block_run

theorem prefix_run44 : jetRun [] programPrefix44=some tracePrefix44 :=
  compose_runs [] tracePrefix43 tracePrefix44 programPrefix43 programBlock43
    prefix_run43 MacroRawBlock43.block_run

theorem prefix_run45 : jetRun [] programPrefix45=some tracePrefix45 :=
  compose_runs [] tracePrefix44 tracePrefix45 programPrefix44 programBlock44
    prefix_run44 MacroRawBlock44.block_run

theorem prefix_run46 : jetRun [] programPrefix46=some tracePrefix46 :=
  compose_runs [] tracePrefix45 tracePrefix46 programPrefix45 programBlock45
    prefix_run45 MacroRawBlock45.block_run

theorem prefix_run47 : jetRun [] programPrefix47=some tracePrefix47 :=
  compose_runs [] tracePrefix46 tracePrefix47 programPrefix46 programBlock46
    prefix_run46 MacroRawBlock46.block_run

theorem prefix_run48 : jetRun [] programPrefix48=some tracePrefix48 :=
  compose_runs [] tracePrefix47 tracePrefix48 programPrefix47 programBlock47
    prefix_run47 MacroRawBlock47.block_run

theorem prefix_run49 : jetRun [] programPrefix49=some tracePrefix49 :=
  compose_runs [] tracePrefix48 tracePrefix49 programPrefix48 programBlock48
    prefix_run48 MacroRawBlock48.block_run

theorem prefix_run50 : jetRun [] programPrefix50=some tracePrefix50 :=
  compose_runs [] tracePrefix49 tracePrefix50 programPrefix49 programBlock49
    prefix_run49 MacroRawBlock49.block_run

theorem prefix_run51 : jetRun [] programPrefix51=some tracePrefix51 :=
  compose_runs [] tracePrefix50 tracePrefix51 programPrefix50 programBlock50
    prefix_run50 MacroRawBlock50.block_run

theorem macro_jet_run : jetRun [] program=some proposedTrace := prefix_run51

theorem macro_good : ∀ f, f∈facets proposedTrace → Good f := MacroRawGeometry.macro_good

theorem macro_history_good (ss : List Step) (out : List Facet)
    (hs : ∀ s, s∈ss → s.birth.Valid)
    (hr : history (facets proposedTrace) ss=some out) : ∀ f, f∈out → Good f :=
  history_good (facets proposedTrace) ss out macro_good hs hr

theorem literal_macro_history_good (js : List Jet) (ss : List Step) (out : List Facet)
    (hm : jetRun [] program=some js) (hs : ∀ s, s∈ss → s.birth.Valid)
    (hr : history (facets js) ss=some out) : ∀ f, f∈out → Good f := by
  have he := Option.some.inj (macro_jet_run.symm.trans hm)
  subst js
  exact macro_history_good ss out hs hr

end ConvexUnfolding.SectionC.MacroRawBase
