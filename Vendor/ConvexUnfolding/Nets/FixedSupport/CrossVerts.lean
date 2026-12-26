module

public import ConvexUnfolding.Nets.FixedSupport.CellData
public import ConvexUnfolding.Nets.FixedSupport.CrossFast

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
Generated.
Per-vertex macro-triangle certificates (901 labels). -/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC.FixedGuardData

theorem vcert_chunk0 : rangeAll (vcertOK vtab vcert) 0 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk1 : rangeAll (vcertOK vtab vcert) 50 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk2 : rangeAll (vcertOK vtab vcert) 100 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk3 : rangeAll (vcertOK vtab vcert) 150 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk4 : rangeAll (vcertOK vtab vcert) 200 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk5 : rangeAll (vcertOK vtab vcert) 250 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk6 : rangeAll (vcertOK vtab vcert) 300 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk7 : rangeAll (vcertOK vtab vcert) 350 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk8 : rangeAll (vcertOK vtab vcert) 400 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk9 : rangeAll (vcertOK vtab vcert) 450 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk10 : rangeAll (vcertOK vtab vcert) 500 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk11 : rangeAll (vcertOK vtab vcert) 550 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk12 : rangeAll (vcertOK vtab vcert) 600 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk13 : rangeAll (vcertOK vtab vcert) 650 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk14 : rangeAll (vcertOK vtab vcert) 700 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk15 : rangeAll (vcertOK vtab vcert) 750 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk16 : rangeAll (vcertOK vtab vcert) 800 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk17 : rangeAll (vcertOK vtab vcert) 850 50=true := by
  rw [← vcertOKT_eq]; decide +kernel

theorem vcert_chunk18 : rangeAll (vcertOK vtab vcert) 900 1=true := by
  rw [← vcertOKT_eq]; decide +kernel

end ConvexUnfolding.SectionH.FixedSupport.Cert
