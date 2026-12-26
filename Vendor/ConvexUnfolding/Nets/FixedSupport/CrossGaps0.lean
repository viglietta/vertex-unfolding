module

public import ConvexUnfolding.Nets.FixedSupport.CellData
public import ConvexUnfolding.Nets.FixedSupport.GapFast

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
Generated.
Coarse gap checks, cells 0..5. -/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC.FixedGuardData

theorem gap_cell0 : gapCell glob vtab cellLabels cellInfo 0=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell1 : gapCell glob vtab cellLabels cellInfo 1=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell2 : gapCell glob vtab cellLabels cellInfo 2=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell3 : gapCell glob vtab cellLabels cellInfo 3=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell4 : gapCell glob vtab cellLabels cellInfo 4=true := by
  rw [← gapCellS_eq]; decide +kernel

theorem gap_cell5 : gapCell glob vtab cellLabels cellInfo 5=true := by
  rw [← gapCellS_eq]; decide +kernel

end ConvexUnfolding.SectionH.FixedSupport.Cert
