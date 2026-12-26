module

public import ConvexUnfolding.Nets.FixedSupport.CellData
public import ConvexUnfolding.Nets.FixedSupport.GapFast

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
Generated.
Coarse gap checks, cells 18..23. -/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC.FixedGuardData

theorem gap_cell18 : gapCell glob vtab cellLabels cellInfo 18=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell19 : gapCell glob vtab cellLabels cellInfo 19=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell20 : gapCell glob vtab cellLabels cellInfo 20=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell21 : gapCell glob vtab cellLabels cellInfo 21=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell22 : gapCell glob vtab cellLabels cellInfo 22=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell23 : gapCell glob vtab cellLabels cellInfo 23=true := by
  rw [← gapCellS_eq]; decide +kernel

end ConvexUnfolding.SectionH.FixedSupport.Cert
