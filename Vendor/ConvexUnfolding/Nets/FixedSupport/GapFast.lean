module

public import ConvexUnfolding.Nets.FixedSupport.CrossFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The coarse gap loop with a sorted label list

`gapLoop` tests every table vertex for membership in the closed cell by a scan of the cell's
labels. When the labels are strictly increasing (`incr`), `gapLoopS` walks them alongside the
table instead; `gapLoopS_eq` proves the two loops equal, and `gapCellS_eq` gives the cell check.
-/

@[expose] public section
namespace ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.HistoryPlan

/-- `l` is strictly increasing with every entry at least `m`. -/
def incr : Nat → List Nat → Bool
  | _,[] => true
  | m,k::ks => Nat.ble m k && incr (k+1) ks

theorem memNat_incr (i : Nat) : ∀ (m : Nat) (l : List Nat), incr m l = true → i < m →
    memNat i l = false
  | _,[],_,_ => rfl
  | m,k::ks,h,hi => by
    simp only [incr, Bool.and_eq_true] at h
    have hk := Nat.le_of_ble_eq_true h.1
    simp only [memNat, Bool.or_eq_false_iff]
    refine ⟨?_, memNat_incr i (k+1) ks h.2 (by omega)⟩
    cases e : Nat.beq i k
    · rfl
    · have := Nat.eq_of_beq_eq_true e; omega

/-- `gapLoop`, with the cell labels consumed in order. -/
def gapLoopS (G : CGlob) (info : CellInfo) (pC : FPre) : List Nat → Nat → List VRec → Bool
  | _,_,[] => true
  | [],j,z::zs => gapOK G info pC z && gapLoopS G info pC [] (j+1) zs
  | k::ks,j,z::zs => if Nat.beq j k then gapLoopS G info pC ks (j+1) zs
      else gapOK G info pC z && gapLoopS G info pC (k::ks) (j+1) zs

theorem gapLoopS_eq (G : CGlob) (info : CellInfo) (pC : FPre) (js0 : List Nat) :
    ∀ (vt : List VRec) (js : List Nat) (j : Nat), incr j js = true →
      (∀ i, j ≤ i → memNat i js0 = memNat i js) →
      gapLoopS G info pC js j vt = gapLoop G info pC js0 j vt
  | [],_,_,_,_ => by cases ‹List Nat› <;> rfl
  | z::zs,[],j,_,hm => by
    have h0 : memNat j js0 = false := by rw [hm j (Nat.le_refl j)]; rfl
    simp only [gapLoopS, gapLoop, h0, Bool.false_or]
    rw [gapLoopS_eq G info pC js0 zs [] (j+1) rfl (fun i hi => hm i (by omega))]
  | z::zs,k::ks,j,hs,hm => by
    simp only [incr, Bool.and_eq_true] at hs
    have hjk := Nat.le_of_ble_eq_true hs.1
    by_cases e : j = k
    · subst e
      have h1 : memNat j js0 = true := by rw [hm j (Nat.le_refl j)]; simp [memNat, Nat.beq_refl]
      simp only [gapLoopS, Nat.beq_refl, ↓reduceIte, gapLoop, h1, Bool.true_or, Bool.true_and]
      apply gapLoopS_eq G info pC js0 zs ks (j+1) hs.2
      intro i hi
      rw [hm i (by omega)]
      have : Nat.beq i j = false := by
        cases e2 : Nat.beq i j
        · rfl
        · have := Nat.eq_of_beq_eq_true e2; omega
      simp [memNat, this]
    · have hb : Nat.beq j k = false := by
        cases e2 : Nat.beq j k
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true e2) e
      have h0 : memNat j js0 = false := by
        rw [hm j (Nat.le_refl j)]
        simp only [memNat, hb, Bool.false_or]
        exact memNat_incr j (k+1) ks hs.2 (by omega)
      simp only [gapLoopS, hb, Bool.false_eq_true, ↓reduceIte, gapLoop, h0, Bool.false_or]
      rw [gapLoopS_eq G info pC js0 zs (k::ks) (j+1)
        (by simp only [incr, Bool.and_eq_true]; exact ⟨Nat.ble_eq_true_of_le (by omega), hs.2⟩)
        (fun i hi => hm i (by omega))]

/-- The gap loop of a cell, through `gapLoopS` when the labels are increasing. -/
def gapLoopC (G : CGlob) (info : CellInfo) (pC : FPre) (js : List Nat) : Bool :=
  if incr 0 js then gapLoopS G info pC js 0 vtab else gapLoop G info pC js 0 vtab

theorem gapLoopC_eq (G : CGlob) (info : CellInfo) (pC : FPre) (js : List Nat) :
    gapLoopC G info pC js = gapLoop G info pC js 0 vtab := by
  unfold gapLoopC
  split
  · exact gapLoopS_eq G info pC js vtab js 0 (by assumption) (fun _ _ => rfl)
  · rfl

def gapCellS (G : CGlob) (C : Nat) : Bool :=
  match macroLabels[C]?,cellInfo[C]?,FastTable.get none cellLabelsT C with
  | some ct,some info,some js =>
    match FastTable.get none vtabT ct.1,FastTable.get none vtabT ct.2.1,
      FastTable.get none vtabT ct.2.2 with
    | some A,some B,some Cc => gapLoopC G info (mkPre A B Cc) js
    | _,_,_ => false
  | _,_,_ => false

theorem gapCellS_eq (G : CGlob) : gapCellS G = gapCell G vtab cellLabels cellInfo := by
  rw [← gapCellT_eq]
  funext C
  simp only [gapCellS, gapCellT, gapLoopC_eq]
  rfl

end ConvexUnfolding.SectionH.FixedSupport.Cert
