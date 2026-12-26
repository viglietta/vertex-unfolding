module

public import ConvexUnfolding.Nets.FixedSupport.IntraFast2
public import ConvexUnfolding.Nets.FixedSupport.CellData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
Generated.
Same-cell rows, facets 0..149. -/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC.FixedGuardData

theorem intra_chunk0 : rangeAll (intraOK glob vtab labels14 facetCell cellLabels) 0 15=true := by
  rw [← intraOKT_eq]; decide +kernel

theorem intra_chunk1 : rangeAll (intraOK glob vtab labels14 facetCell cellLabels) 15 15=true := by
  rw [← intraOKT_eq]; decide +kernel

theorem intra_chunk2 : rangeAll (intraOK glob vtab labels14 facetCell cellLabels) 30 15=true := by
  rw [← intraOKT_eq]; decide +kernel

theorem intra_chunk3 : rangeAll (intraOK glob vtab labels14 facetCell cellLabels) 45 15=true := by
  rw [← intraOKT_eq]; decide +kernel

theorem intra_chunk4 : rangeAll (intraOK glob vtab labels14 facetCell cellLabels) 60 15=true := by
  rw [← intraOKT_eq]; decide +kernel

theorem intra_chunk5 : rangeAll (intraOK glob vtab labels14 facetCell cellLabels) 75 15=true := by
  rw [← intraOKT_eq]; decide +kernel

theorem intra_chunk6 : rangeAll (intraOK glob vtab labels14 facetCell cellLabels) 90 15=true := by
  rw [← intraOKT_eq]; decide +kernel

theorem intra_chunk7 : rangeAll (intraOK glob vtab labels14 facetCell cellLabels) 105 15=true := by
  rw [← intraOKT_eq]; decide +kernel

theorem intra_chunk8 : rangeAll (intraOK glob vtab labels14 facetCell cellLabels) 120 15=true := by
  rw [← intraOKT_eq]; decide +kernel

theorem intra_chunk9 : rangeAll (intraOK glob vtab labels14 facetCell cellLabels) 135 15=true := by
  rw [← intraOKT_eq]; decide +kernel

end ConvexUnfolding.SectionH.FixedSupport.Cert
