module

public import ConvexUnfolding.Nets.FixedSupport.CellData
public import ConvexUnfolding.Nets.FixedSupport.GapFast

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
Generated.
Coarse gap checks, cells 12..17. -/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC.FixedGuardData

theorem gap_cell12 : gapCell glob vtab cellLabels cellInfo 12=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell13 : gapCell glob vtab cellLabels cellInfo 13=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell14 : gapCell glob vtab cellLabels cellInfo 14=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell15 : gapCell glob vtab cellLabels cellInfo 15=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell16 : gapCell glob vtab cellLabels cellInfo 16=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell17 : gapCell glob vtab cellLabels cellInfo 17=true := by
  rw [← gapCellS_eq]; decide +kernel

end ConvexUnfolding.SectionH.FixedSupport.Cert
