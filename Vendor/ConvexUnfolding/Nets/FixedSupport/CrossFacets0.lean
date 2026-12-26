module

public import ConvexUnfolding.Nets.FixedSupport.CellData
public import ConvexUnfolding.Nets.FixedSupport.CrossFast

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
Generated.
Per-facet cross-cell checks (facets 0..899). -/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC.FixedGuardData

theorem facetx_chunk0 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 0 100=true := by
  rw [← facetXOKT_eq]; decide +kernel

theorem facetx_chunk1 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 100 100=true := by
  rw [← facetXOKT_eq]; decide +kernel

theorem facetx_chunk2 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 200 100=true := by
  rw [← facetXOKT_eq]; decide +kernel

theorem facetx_chunk3 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 300 100=true := by
  rw [← facetXOKT_eq]; decide +kernel

theorem facetx_chunk4 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 400 100=true := by
  rw [← facetXOKT_eq]; decide +kernel

theorem facetx_chunk5 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 500 100=true := by
  rw [← facetXOKT_eq]; decide +kernel

theorem facetx_chunk6 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 600 100=true := by
  rw [← facetXOKT_eq]; decide +kernel

theorem facetx_chunk7 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 700 100=true := by
  rw [← facetXOKT_eq]; decide +kernel

theorem facetx_chunk8 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 800 100=true := by
  rw [← facetXOKT_eq]; decide +kernel

end ConvexUnfolding.SectionH.FixedSupport.Cert
