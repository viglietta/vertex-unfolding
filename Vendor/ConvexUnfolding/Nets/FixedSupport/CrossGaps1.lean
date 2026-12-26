module

public import ConvexUnfolding.Nets.FixedSupport.CellData
public import ConvexUnfolding.Nets.FixedSupport.GapFast

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
Generated.
Coarse gap checks, cells 6..11. -/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC.FixedGuardData

theorem gap_cell6 : gapCell glob vtab cellLabels cellInfo 6=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell7 : gapCell glob vtab cellLabels cellInfo 7=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell8 : gapCell glob vtab cellLabels cellInfo 8=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell9 : gapCell glob vtab cellLabels cellInfo 9=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell10 : gapCell glob vtab cellLabels cellInfo 10=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell11 : gapCell glob vtab cellLabels cellInfo 11=true := by
  rw [← gapCellS_eq]; decide +kernel

end ConvexUnfolding.SectionH.FixedSupport.Cert
