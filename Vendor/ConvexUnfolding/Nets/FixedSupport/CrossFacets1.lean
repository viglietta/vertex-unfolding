module

public import ConvexUnfolding.Nets.FixedSupport.CellData
public import ConvexUnfolding.Nets.FixedSupport.CrossFast

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
Generated.
Per-facet cross-cell checks (facets 900..1799). -/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC.FixedGuardData

theorem facetx_chunk9 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 900 100=true := by
  rw [← facetXOKT_eq]; decide +kernel

theorem facetx_chunk10 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 1000 100=true := by
  rw [← facetXOKT_eq]; decide +kernel

theorem facetx_chunk11 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 1100 100=true := by
  rw [← facetXOKT_eq]; decide +kernel

theorem facetx_chunk12 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 1200 100=true := by
  rw [← facetXOKT_eq]; decide +kernel

theorem facetx_chunk13 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 1300 100=true := by
  rw [← facetXOKT_eq]; decide +kernel

theorem facetx_chunk14 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 1400 100=true := by
  rw [← facetXOKT_eq]; decide +kernel

theorem facetx_chunk15 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 1500 100=true := by
  rw [← facetXOKT_eq]; decide +kernel

theorem facetx_chunk16 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 1600 100=true := by
  rw [← facetXOKT_eq]; decide +kernel

theorem facetx_chunk17 : rangeAll (facetXOK vtab labels14 facetCell cellInfo) 1700 98=true := by
  rw [← facetXOKT_eq]; decide +kernel

end ConvexUnfolding.SectionH.FixedSupport.Cert
